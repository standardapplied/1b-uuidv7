/*
 * Copyright (c) 2026 madpillar
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.entries.madpillar_aes_xadd;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.security.GeneralSecurityException;
import java.security.SecureRandom;
import java.util.Arrays;
import java.util.Objects;
import java.util.UUID;
import java.util.function.LongSupplier;
import javax.crypto.Cipher;
import javax.crypto.spec.IvParameterSpec;
import javax.crypto.spec.SecretKeySpec;

/**
 * High-throughput RFC 9562 UUIDv7 generator using a single-atomic-operation ({@link
 * VarHandle#getAndAdd}, compiling to {@code LOCK XADD} on x86-64) same-millisecond fast path over
 * immutable-base {@code Epoch} state with serialized millisecond/epoch transitions, a separate
 * read-mostly timestamp high-water mark, per-thread AES-256-CTR CSPRNG with 4 MiB periodic
 * deterministic rekeying and best-effort wiping, and prefix-cached 5-store SWAR {@link VarHandle}
 * ASCII formatting.
 *
 * <p>Bit layout (RFC 9562 §5.7 + §6.2 Method 1 dedicated 42-bit counter):
 *
 * <pre>
 * MSB (64 bits): [48-bit unix_ts_ms] [4-bit ver=0111] [12-bit counter[41:30]]
 * LSB (64 bits): [2-bit var=10]      [30-bit counter[29:0]] [32-bit CSPRNG]
 * </pre>
 *
 * <p>Packed 64-bit atomic {@code Epoch.state} layout:
 *
 * <pre>
 * Bit 63      : SEALED_BIT   (1 = epoch permanently retired; fast-path rejects and reloads)
 * Bits 62..43 : tsDelta      (20-bit unsigned ms offset from immutable Epoch.baseTs, ~17.47 min)
 * Bit 42      : OVERFLOW_BIT (1 = 42-bit counter carried past MAX_COUNTER; enters slow path)
 * Bits 41..0  : counter      (42-bit monotonic counter, 0 .. 0x3FF_FFFF_FFFF; >= 2.2T IDs/ms)
 * </pre>
 *
 * <p><strong>Arithmetic refinement invariant on retired/overflowed epochs:</strong> Once {@code
 * OVERFLOW_BIT} or {@code SEALED_BIT} is set on an {@code Epoch}, each concurrently in-flight
 * caller that already snapshotted that {@code Epoch} reference can apply at most one {@code
 * getAndAdd(1L)} before falling back to {@code slowPath}, which replaces {@code currentEpoch} (or
 * resets {@code cachedTs = -1L} on terminal exhaustion so subsequent calls bypass the fast path
 * completely). Clearing {@code OVERFLOW_BIT} or {@code SEALED_BIT} by 64-bit wraparound would
 * require at least {@code 2^42} (~4.4 trillion) simultaneously suspended in-flight threads holding
 * the same retired {@code Epoch}, which is impossible on any 64-bit JVM.
 */
public final class MadpillarAesXaddFactory implements UuidV7Factory {

  @Override
  public UuidV7Generator create(LongSupplier clockMillis) {
    return new MadpillarAesXaddGenerator(clockMillis);
  }

  /** Best-effort 128-byte cache-line isolation via inheritance hierarchy. */
  private abstract static class PadLeft {
    @SuppressWarnings("unused")
    int plGap;

    @SuppressWarnings("unused")
    long pl0, pl1, pl2, pl3, pl4, pl5, pl6, pl7, pl8, pl9, pl10, pl11, pl12, pl13, pl14, pl15;
  }

  /** Read-mostly fields written at most once per millisecond or on epoch rotation. */
  private abstract static class ReadMostlyHolder extends PadLeft {
    @SuppressWarnings("unused")
    volatile long cachedTs = -1L;

    @SuppressWarnings("unused")
    volatile Epoch currentEpoch = null;
  }

  private abstract static class PadRight extends ReadMostlyHolder {
    @SuppressWarnings("unused")
    long pr0, pr1, pr2, pr3, pr4, pr5, pr6, pr7, pr8, pr9, pr10, pr11, pr12, pr13, pr14, pr15;
  }

  /**
   * 128-byte-isolated immutable-base Epoch: {@code baseTs} lives in the leaf subclass strictly
   * after {@code EpochPadRight} so HotSpot field packing cannot co-locate {@code baseTs} with the
   * contended {@code state} field.
   */
  private abstract static class EpochPadLeft {
    @SuppressWarnings("unused")
    int epGap;

    @SuppressWarnings("unused")
    long ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, ep10, ep11, ep12, ep13, ep14, ep15;
  }

  private abstract static class EpochStateHolder extends EpochPadLeft {
    @SuppressWarnings("unused")
    volatile long state;
  }

  private abstract static class EpochPadRight extends EpochStateHolder {
    @SuppressWarnings("unused")
    long eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9, eq10, eq11, eq12, eq13, eq14, eq15;
  }

  static final class Epoch extends EpochPadRight {
    final long baseTs;

    Epoch(long baseTs, long initialState) {
      this.baseTs = baseTs;
      this.state = initialState;
    }
  }

  static final class MadpillarAesXaddGenerator extends PadRight implements UuidV7Generator {

    static final int COUNTER_BITS = 42;
    static final long MAX_COUNTER = (1L << COUNTER_BITS) - 1L; // 0x03FF_FFFF_FFFFL
    static final long SEED_MASK = (1L << (COUNTER_BITS - 1)) - 1L; // 0x01FF_FFFF_FFFFL (guard bit 0)

    static final int OVERFLOW_SHIFT = COUNTER_BITS; // 42
    static final int DELTA_SHIFT = COUNTER_BITS + 1; // 43
    static final int DELTA_BITS = 63 - DELTA_SHIFT; // 20 bits -> 1,048,575 ms (~17.47 min)
    static final long MAX_DELTA = (1L << DELTA_BITS) - 1L;

    static final long OVERFLOW_BIT = 1L << OVERFLOW_SHIFT;
    static final long SEALED_BIT = Long.MIN_VALUE;
    static final long INVALID_MASK = SEALED_BIT | OVERFLOW_BIT;

    private static final long VERSION_7 = 0x7000L;
    private static final long VARIANT_RFC9562 = 0x8000_0000_0000_0000L;
    private static final long LOW_30_MASK = 0x3FFF_FFFFL;
    private static final int MAX_CAS_RETRIES = 4;

    private static final VarHandle CACHED_TS;
    private static final VarHandle CURRENT_EPOCH;
    private static final VarHandle EPOCH_STATE;
    private static final VarHandle LE_LONG =
        MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LE_INT =
        MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);

    /** Immutable 16 KiB zero plaintext for AES-256-CTR keystream generation. */
    private static final byte[] ZERO_BLOCK = new byte[16_384];

    /** Little-endian 2-byte lowercase ASCII hex pair lookup table (256 ints = 1 KiB). */
    private static final int[] HEX_PAIRS = new int[256];

    static {
      try {
        MethodHandles.Lookup l = MethodHandles.lookup();
        CACHED_TS = l.findVarHandle(ReadMostlyHolder.class, "cachedTs", long.class);
        CURRENT_EPOCH = l.findVarHandle(ReadMostlyHolder.class, "currentEpoch", Epoch.class);
        EPOCH_STATE = l.findVarHandle(EpochStateHolder.class, "state", long.class);
      } catch (ReflectiveOperationException e) {
        throw new ExceptionInInitializerError(e);
      }

      byte[] digits = {
        '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'
      };
      for (int i = 0; i < 256; i++) {
        int hi = digits[i >>> 4] & 0xFF;
        int lo = digits[i & 0xF] & 0xFF;
        HEX_PAIRS[i] = hi | (lo << 8);
      }
    }

    private final LongSupplier clockMillis;
    private final Object slowLock = new Object();
    private volatile boolean exhausted = false;

    private final ThreadLocal<ThreadState> threadState = ThreadLocal.withInitial(ThreadState::new);

    MadpillarAesXaddGenerator(LongSupplier clockMillis) {
      this.clockMillis = Objects.requireNonNull(clockMillis, "clockMillis");
    }

    @Override
    public UUID next() {
      long rawNow = clockMillis.getAsLong();
      if (rawNow > UuidV7Order.MAX_TIMESTAMP) {
        throw new IllegalStateException("Clock exceeds 48-bit UUIDv7 timestamp range");
      }
      ThreadState ts = threadState.get();
      long rand32 = nextSlotAndRand32(Math.max(0L, rawNow), ts);
      long slotCnt = ts.slotCnt;
      long msb = (ts.slotTs << 16) | VERSION_7 | (slotCnt >>> 30);
      long lsb = VARIANT_RFC9562 | ((slotCnt & LOW_30_MASK) << 32) | rand32;
      return new UUID(msb, lsb);
    }

    private long nextSlotAndRand32(long now, ThreadState ts) {
      long rand32 = Integer.toUnsignedLong(ts.csprng.nextInt());

      if (now <= (long) CACHED_TS.getAcquire(this)) {
        Epoch ep = (Epoch) CURRENT_EPOCH.getAcquire(this);
        if (ep != null) {
          long next = (long) EPOCH_STATE.getAndAdd(ep, 1L) + 1L;
          if ((next & INVALID_MASK) == 0L) {
            ts.slotTs = ep.baseTs + (next >>> DELTA_SHIFT);
            ts.slotCnt = next & MAX_COUNTER;
            return rand32;
          }
        }
      }

      slowPath(now, ts);
      return rand32;
    }

    @Override
    public void nextAscii(byte[] dst, int offset) {
      Objects.requireNonNull(dst, "dst");
      Objects.checkFromIndexSize(offset, ASCII_LENGTH, dst.length);

      long rawNow = clockMillis.getAsLong();
      if (rawNow > UuidV7Order.MAX_TIMESTAMP) {
        throw new IllegalStateException("Clock exceeds 48-bit UUIDv7 timestamp range");
      }
      long now = Math.max(0L, rawNow);

      ThreadState ts = threadState.get();
      int rand32 = ts.csprng.nextInt();

      int[] hp = HEX_PAIRS;
      long randHiHex =
          ((long) hp[(rand32 >>> 24) & 0xFF] << 32) | ((long) hp[(rand32 >>> 16) & 0xFF] << 48);
      int w4 = hp[(rand32 >>> 8) & 0xFF] | (hp[rand32 & 0xFF] << 16);

      if (now <= (long) CACHED_TS.getAcquire(this)) {
        Epoch ep = (Epoch) CURRENT_EPOCH.getAcquire(this);
        if (ep != null) {
          long next = (long) EPOCH_STATE.getAndAdd(ep, 1L) + 1L;
          if ((next & INVALID_MASK) == 0L) {
            long prefixKey = next >>> 16;
            if (ep != ts.asciiEp || prefixKey != ts.asciiPrefixKey) {
              ts.updateAsciiPrefix(
                  ep, prefixKey, ep.baseTs + (next >>> DELTA_SHIFT), next & MAX_COUNTER);
            }
            long w3 =
                (long) hp[(int) ((next >>> 8) & 0xFF)]
                    | ((long) hp[(int) (next & 0xFF)] << 16)
                    | randHiHex;
            LE_LONG.set(dst, offset, ts.w0);
            LE_LONG.set(dst, offset + 8, ts.w1);
            LE_LONG.set(dst, offset + 16, ts.w2);
            LE_LONG.set(dst, offset + 24, w3);
            LE_INT.set(dst, offset + 32, w4);
            return;
          }
        }
      }

      nextAsciiSlow(now, ts, randHiHex, w4, dst, offset);
    }

    private void nextAsciiSlow(
        long now, ThreadState ts, long randHiHex, int w4, byte[] dst, int offset) {
      slowPath(now, ts);
      long slotCnt = ts.slotCnt;
      ts.updateAsciiPrefix(ts.slotEp, ts.slotPrefixKey, ts.slotTs, slotCnt);
      int[] hp = HEX_PAIRS;
      long w3 =
          (long) hp[(int) ((slotCnt >>> 8) & 0xFF)]
              | ((long) hp[(int) (slotCnt & 0xFF)] << 16)
              | randHiHex;
      LE_LONG.set(dst, offset, ts.w0);
      LE_LONG.set(dst, offset + 8, ts.w1);
      LE_LONG.set(dst, offset + 16, ts.w2);
      LE_LONG.set(dst, offset + 24, w3);
      LE_INT.set(dst, offset + 32, w4);
    }

    /**
     * Serialized slow path for initial epoch creation, millisecond advancement, 42-bit counter
     * rollover, epoch rotation, or terminal timestamp exhaustion.
     *
     * <p>The randomized counter seed is drawn from the caller's thread-local CSPRNG <em>before</em>
     * acquiring {@code slowLock} so AES-CTR buffer refills or periodic rekeys never execute inside
     * the global monitor.
     */
    private void slowPath(long now, ThreadState ts) {
      if (exhausted) {
        throw new IllegalStateException("UUIDv7 48-bit timestamp exhausted");
      }
      long seed = ts.csprng.nextLong() & SEED_MASK;

      synchronized (slowLock) {
        if (exhausted) {
          throw new IllegalStateException("UUIDv7 48-bit timestamp exhausted");
        }
        Epoch ep = this.currentEpoch;
        if (ep == null) {
          Epoch first = new Epoch(now, seed);
          CURRENT_EPOCH.setRelease(this, first);
          CACHED_TS.setRelease(this, now);
          ts.recordSlowSlot(first, seed >>> 16, now, seed);
          return;
        }

        long cur = (long) EPOCH_STATE.getAcquire(ep);
        if ((cur & INVALID_MASK) == 0L) {
          long curTs = ep.baseTs + (cur >>> DELTA_SHIFT);
          if (now <= curTs) {
            long next = (long) EPOCH_STATE.getAndAdd(ep, 1L) + 1L;
            if ((next & INVALID_MASK) == 0L) {
              ts.recordSlowSlot(
                  ep, next >>> 16, ep.baseTs + (next >>> DELTA_SHIFT), next & MAX_COUNTER);
              return;
            }
            cur = next;
          } else {
            long newDelta = now - ep.baseTs;
            if (newDelta <= MAX_DELTA) {
              long target = (newDelta << DELTA_SHIFT) | seed;
              for (int attempt = 0; attempt < MAX_CAS_RETRIES; attempt++) {
                if (EPOCH_STATE.compareAndSet(ep, cur, target)) {
                  CACHED_TS.setRelease(this, now);
                  ts.recordSlowSlot(ep, target >>> 16, now, seed);
                  return;
                }
                cur = (long) EPOCH_STATE.getAcquire(ep);
                if ((cur & INVALID_MASK) != 0L) {
                  break;
                }
              }
            }
            Epoch nextEp = new Epoch(now, seed);
            EPOCH_STATE.getAndBitwiseOr(ep, SEALED_BIT);
            CURRENT_EPOCH.setRelease(this, nextEp);
            CACHED_TS.setRelease(this, now);
            ts.recordSlowSlot(nextEp, seed >>> 16, now, seed);
            return;
          }
        }

        long curTs = ep.baseTs + ((cur & ~SEALED_BIT) >>> DELTA_SHIFT);
        long nextTs;
        if (now > curTs) {
          nextTs = now;
        } else if (curTs == UuidV7Order.MAX_TIMESTAMP) {
          EPOCH_STATE.getAndBitwiseOr(ep, SEALED_BIT);
          exhausted = true;
          CACHED_TS.setRelease(this, -1L);
          throw new IllegalStateException("UUIDv7 48-bit timestamp exhausted");
        } else {
          nextTs = curTs + 1L;
        }

        Epoch nextEp = new Epoch(nextTs, seed);
        EPOCH_STATE.getAndBitwiseOr(ep, SEALED_BIT);
        CURRENT_EPOCH.setRelease(this, nextEp);
        CACHED_TS.setRelease(this, nextTs);
        ts.recordSlowSlot(nextEp, seed >>> 16, nextTs, seed);
      }
    }

    /** Package-private test hook for deterministic rollover, MAX_DELTA, and exhaustion tests. */
    void forceStateForTest(long baseTs, long packedState) {
      synchronized (slowLock) {
        Epoch prev = this.currentEpoch;
        if (prev != null) {
          EPOCH_STATE.getAndBitwiseOr(prev, SEALED_BIT);
        }
        Epoch forced = new Epoch(baseTs, packedState);
        exhausted = false;
        CURRENT_EPOCH.setRelease(this, forced);
        CACHED_TS.setRelease(this, baseTs + ((packedState & ~SEALED_BIT) >>> DELTA_SHIFT));
      }
    }

    static void formatAscii(long msb, long lsb, byte[] dst, int offset) {
      int[] hp = HEX_PAIRS;
      long w0 =
          (long) hp[(int) (msb >>> 56)]
              | ((long) hp[(int) ((msb >>> 48) & 0xFF)] << 16)
              | ((long) hp[(int) ((msb >>> 40) & 0xFF)] << 32)
              | ((long) hp[(int) ((msb >>> 32) & 0xFF)] << 48);
      long w1 =
          ((long) '-')
              | ((long) hp[(int) ((msb >>> 24) & 0xFF)] << 8)
              | ((long) hp[(int) ((msb >>> 16) & 0xFF)] << 24)
              | (((long) '-') << 40)
              | ((long) hp[(int) ((msb >>> 8) & 0xFF)] << 48);
      long w2 =
          (long) hp[(int) (msb & 0xFF)]
              | (((long) '-') << 16)
              | ((long) hp[(int) (lsb >>> 56)] << 24)
              | ((long) hp[(int) ((lsb >>> 48) & 0xFF)] << 40)
              | (((long) '-') << 56);
      long w3 =
          (long) hp[(int) ((lsb >>> 40) & 0xFF)]
              | ((long) hp[(int) ((lsb >>> 32) & 0xFF)] << 16)
              | ((long) hp[(int) ((lsb >>> 24) & 0xFF)] << 32)
              | ((long) hp[(int) ((lsb >>> 16) & 0xFF)] << 48);
      int w4 = hp[(int) ((lsb >>> 8) & 0xFF)] | (hp[(int) (lsb & 0xFF)] << 16);

      LE_LONG.set(dst, offset, w0);
      LE_LONG.set(dst, offset + 8, w1);
      LE_LONG.set(dst, offset + 16, w2);
      LE_LONG.set(dst, offset + 24, w3);
      LE_INT.set(dst, offset + 32, w4);
    }

    private static final class ThreadState {
      final AesCtrCsprng csprng = new AesCtrCsprng();
      long slotTs;
      long slotCnt;
      Epoch slotEp;
      long slotPrefixKey;

      Epoch asciiEp;
      long asciiPrefixKey = Long.MIN_VALUE;
      long cachedAsciiMsb = Long.MIN_VALUE;
      long w0;
      long w1;
      long m0;
      long w2;

      void recordSlowSlot(Epoch ep, long prefixKey, long tsVal, long cntVal) {
        slotEp = ep;
        slotPrefixKey = prefixKey;
        slotTs = tsVal;
        slotCnt = cntVal;
      }

      void updateAsciiPrefix(Epoch ep, long prefixKey, long tsVal, long cntVal) {
        long msb = (tsVal << 16) | VERSION_7 | (cntVal >>> 30);
        int lsbHi16 = 0x8000 | (int) ((cntVal >>> 16) & 0x3FFF);
        int[] hp = HEX_PAIRS;
        if (msb != cachedAsciiMsb) {
          cachedAsciiMsb = msb;
          w0 =
              (long) hp[(int) (msb >>> 56)]
                  | ((long) hp[(int) ((msb >>> 48) & 0xFF)] << 16)
                  | ((long) hp[(int) ((msb >>> 40) & 0xFF)] << 32)
                  | ((long) hp[(int) ((msb >>> 32) & 0xFF)] << 48);
          w1 =
              ((long) '-')
                  | ((long) hp[(int) ((msb >>> 24) & 0xFF)] << 8)
                  | ((long) hp[(int) ((msb >>> 16) & 0xFF)] << 24)
                  | (((long) '-') << 40)
                  | ((long) hp[(int) ((msb >>> 8) & 0xFF)] << 48);
          m0 = hp[(int) (msb & 0xFF)];
        }
        w2 =
            m0
                | (((long) '-') << 16)
                | ((long) hp[lsbHi16 >>> 8] << 24)
                | ((long) hp[lsbHi16 & 0xFF] << 40)
                | (((long) '-') << 56);
        asciiEp = ep;
        asciiPrefixKey = prefixKey;
      }
    }

    /**
     * Thread-local AES-256-CTR CSPRNG seeded from OS entropy ({@link SecureRandom}) with 4 MiB
     * periodic deterministic rekeying, best-effort temporary-key wiping, and fail-closed poisoning
     * on provider errors.
     */
    static final class AesCtrCsprng {
      static final int BUF_SIZE = ZERO_BLOCK.length; // 16,384 bytes
      static final int REKEY_KEY_BYTES = 32; // AES-256
      static final int REKEY_IV_BYTES = 16; // 128-bit CTR IV
      static final int REKEY_HEADER = REKEY_KEY_BYTES + REKEY_IV_BYTES; // 48 bytes (8-aligned)
      static final int REFILLS_PER_REKEY = 256; // 256 * 16 KiB = 4 MiB

      private Cipher cipher;
      private final byte[] buf = new byte[BUF_SIZE];
      private int pos = BUF_SIZE;
      private int refillsUntilRekey = REFILLS_PER_REKEY;
      private boolean poisoned = false;

      AesCtrCsprng() {
        this(new SecureRandom());
      }

      AesCtrCsprng(SecureRandom seedRng) {
        initFresh(seedRng);
      }

      private void initFresh(SecureRandom seedRng) {
        byte[] key = new byte[REKEY_KEY_BYTES];
        byte[] iv = new byte[REKEY_IV_BYTES];
        try {
          seedRng.nextBytes(key);
          seedRng.nextBytes(iv);
          Cipher fresh = Cipher.getInstance("AES/CTR/NoPadding");
          fresh.init(Cipher.ENCRYPT_MODE, new SecretKeySpec(key, "AES"), new IvParameterSpec(iv));
          this.cipher = fresh;
          this.refillsUntilRekey = REFILLS_PER_REKEY;
          this.pos = BUF_SIZE;
          this.poisoned = false;
        } catch (GeneralSecurityException e) {
          throw new IllegalStateException("AES/CTR/NoPadding unavailable", e);
        } finally {
          Arrays.fill(key, (byte) 0);
          Arrays.fill(iv, (byte) 0);
        }
      }

      AesCtrCsprng(byte[] initialKey, byte[] initialIv) {
        try {
          this.cipher = Cipher.getInstance("AES/CTR/NoPadding");
          initCipher(initialKey, initialIv);
        } catch (GeneralSecurityException e) {
          throw new IllegalStateException("AES/CTR/NoPadding unavailable", e);
        }
      }

      int nextInt() {
        int p = pos;
        if (p > BUF_SIZE - 4) {
          refill();
          p = pos;
        }
        int v = (int) LE_INT.get(buf, p);
        pos = p + 4;
        return v;
      }

      long nextLong() {
        int p = pos;
        if (p > BUF_SIZE - 8) {
          refill();
          p = pos;
        }
        long v = (long) LE_LONG.get(buf, p);
        pos = p + 8;
        return v;
      }

      private void refill() {
        if (poisoned) {
          // Recover with a brand-new OS-seeded Cipher instance; never reuse a failed Cipher
          initFresh(new SecureRandom());
        }
        try {
          int written = cipher.update(ZERO_BLOCK, 0, BUF_SIZE, buf, 0);
          if (written != BUF_SIZE) {
            poison();
            throw new IllegalStateException("Short AES-CTR refill: " + written);
          }
          if (refillsUntilRekey <= 1) {
            byte[] nextKey = Arrays.copyOfRange(buf, 0, REKEY_KEY_BYTES);
            byte[] nextIv = Arrays.copyOfRange(buf, REKEY_KEY_BYTES, REKEY_HEADER);
            Arrays.fill(buf, 0, REKEY_HEADER, (byte) 0);
            try {
              initCipher(nextKey, nextIv);
            } finally {
              Arrays.fill(nextKey, (byte) 0);
              Arrays.fill(nextIv, (byte) 0);
            }
            refillsUntilRekey = REFILLS_PER_REKEY;
            pos = REKEY_HEADER;
          } else {
            refillsUntilRekey--;
            pos = 0;
          }
        } catch (GeneralSecurityException e) {
          poison();
          throw new IllegalStateException("AES-CTR CSPRNG refill failed", e);
        } catch (RuntimeException e) {
          poison();
          throw e;
        }
      }

      private void poison() {
        poisoned = true;
        cipher = null;
        pos = BUF_SIZE;
        Arrays.fill(buf, (byte) 0);
      }

      private void initCipher(byte[] key, byte[] iv) throws GeneralSecurityException {
        cipher.init(Cipher.ENCRYPT_MODE, new SecretKeySpec(key, "AES"), new IvParameterSpec(iv));
      }
    }
  }
}
