/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.entries.sail_aes_combiner;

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
 * SAIL Optimized UUIDv7 implementation — per-thread AES-256-CTR CSPRNG with periodic rekeying and
 * best-effort erasure, fixed-slot publication-array flat combining, and zero-allocation SWAR {@link
 * VarHandle} ASCII formatting.
 *
 * <p>Bit layout (RFC 9562 §5.7 + §6.2 Method 1 dedicated 24-bit counter):
 *
 * <pre>
 * MSB (64 bits): [48-bit unix_ts_ms] [4-bit ver=0111] [12-bit counter_hi]
 * LSB (64 bits): [2-bit var=10]      [12-bit counter_lo] [50-bit CSPRNG]
 * </pre>
 *
 * <p>Key design choices:
 *
 * <ul>
 *   <li><strong>Approved CSPRNG (AES-256-CTR + Periodic Rekeying):</strong> Each thread owns an
 *       independent {@code Cipher("AES/CTR/NoPadding")} seeded from OS entropy ({@link
 *       SecureRandom}), leveraging HotSpot's AES-NI / VAES intrinsics to refill a 16 KiB buffer.
 *       Every 256 refills (~4 MiB), the first 48 keystream bytes rotate the AES-256 key and 128-bit
 *       IV and the temporary/header byte arrays are zeroed in place (best-effort erasure on the
 *       JVM).
 *   <li><strong>Fixed-Slot Publication-Array Flat Combining (O(1) memory under thread churn):</strong>
 *       Uses a bounded 64-slot reusable publication pool (zero permanent per-thread retention and
 *       zero O(N^2) registration under virtual-thread or short-lived-thread churn). Uncontended 1T
 *       calls take a single-CAS fast path; contended callers claim a reusable {@link SlotRequest}
 *       (`FREE -> WAITING`), wait with adaptive spin-then-yield backoff, and release (`DONE ->
 *       FREE`). Each combined slot is committed to shared state <em>before</em> waking its waiter,
 *       and unexpected exceptions safely cancel outstanding requests.
 *   <li><strong>Zero-allocation SWAR ASCII formatting:</strong> {@link #nextAscii(byte[], int)}
 *       packs 2-byte lowercase hex pairs from a 1 KiB lookup table and writes all 36 bytes in 5
 *       {@link VarHandle} bulk stores (4 {@code long}s + 1 {@code int}).
 * </ul>
 */
public final class SailAesCombinerFactory implements UuidV7Factory {

  @Override
  public UuidV7Generator create(LongSupplier clockMillis) {
    return new SailAesCombinerGenerator(clockMillis);
  }

  /**
   * Best-effort cache-line isolation on HotSpot: {@code plGap} fills the 4-byte compressed-header
   * gap so subclass hot fields do not pack ahead of the left padding, and {@code statePad} closes
   * the trailing 4-byte gap after {@code counter} so leaf fields stay off the combiner state line.
   */
  private abstract static class PadLeft {
    @SuppressWarnings("unused")
    int plGap;

    @SuppressWarnings("unused")
    long pl0, pl1, pl2, pl3, pl4, pl5, pl6, pl7;
  }

  private abstract static class LockHolder extends PadLeft {
    @SuppressWarnings("unused")
    volatile long lock;
  }

  private abstract static class PadMid extends LockHolder {
    @SuppressWarnings("unused")
    long pm0, pm1, pm2, pm3, pm4, pm5, pm6, pm7;
  }

  private abstract static class StateHolder extends PadMid {
    long lastTimestamp = -1L;
    int counter = 0;

    @SuppressWarnings("unused")
    int statePad;
  }

  private abstract static class PadRight extends StateHolder {
    @SuppressWarnings("unused")
    long pr0, pr1, pr2, pr3, pr4, pr5, pr6, pr7;
  }

  /** High-throughput, globally linearizable UUIDv7 generator. */
  static final class SailAesCombinerGenerator extends PadRight implements UuidV7Generator {

    private static final int COUNTER_BITS = 24;
    private static final int MAX_COUNTER = (1 << COUNTER_BITS) - 1; // 0x00FF_FFFF
    private static final int SEED_MASK = (1 << (COUNTER_BITS - 1)) - 1; // 0x007F_FFFF (guard bit 0)
    private static final long VERSION_7 = 0x7000L;
    private static final long VARIANT_RFC9562 = 0x8000_0000_0000_0000L;
    private static final long RANDOM_50_MASK = 0x0003_FFFF_FFFF_FFFFL;

    private static final int FREE = 0;
    private static final int WAITING = 1;
    private static final int DONE = 2;

    private static final int ERR_NONE = 0;
    private static final int ERR_CLOCK = 1;
    private static final int ERR_EXHAUSTED = 2;

    private static final int SLOT_COUNT = 64; // Fixed O(1) pool — zero leak under thread churn
    private static final int SLOT_MASK = SLOT_COUNT - 1;
    private static final int MAX_COMBINE_PASSES = 64;
    private static final int SPINS_BEFORE_YIELD = 64;

    private static final VarHandle LOCK;
    private static final VarHandle REQ_STATE;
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
        LOCK = l.findVarHandle(LockHolder.class, "lock", long.class);
        REQ_STATE = l.findVarHandle(SlotRequestState.class, "state", int.class);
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
    private final SlotRequest[] slots = new SlotRequest[SLOT_COUNT];
    private final SlotRequest[] scratchBatch = new SlotRequest[SLOT_COUNT];
    private volatile boolean everContended = false;

    // Instance-scoped ThreadLocal guarantees zero shared mutable state across generator instances
    private final ThreadLocal<ThreadState> threadState = ThreadLocal.withInitial(ThreadState::new);

    SailAesCombinerGenerator(LongSupplier clockMillis) {
      this.clockMillis = Objects.requireNonNull(clockMillis, "clockMillis");
      for (int i = 0; i < SLOT_COUNT; i++) {
        slots[i] = new SlotRequest();
      }
    }

    @Override
    public UUID next() {
      ThreadState ts = threadState.get();
      long rand50 = nextWords(ts);
      long msb = (ts.slotTs << 16) | VERSION_7 | ((ts.slotCnt >>> 12) & 0xFFFL);
      long lsb = VARIANT_RFC9562 | (((long) (ts.slotCnt & 0xFFF)) << 50) | rand50;
      return new UUID(msb, lsb);
    }

    @Override
    public void nextAscii(byte[] dst, int offset) {
      Objects.requireNonNull(dst, "dst");
      Objects.checkFromIndexSize(offset, ASCII_LENGTH, dst.length);

      ThreadState ts = threadState.get();
      long rand50 = nextWords(ts);
      long msb = (ts.slotTs << 16) | VERSION_7 | ((ts.slotCnt >>> 12) & 0xFFFL);
      long lsb = VARIANT_RFC9562 | (((long) (ts.slotCnt & 0xFFF)) << 50) | rand50;

      formatAsciiSwar(msb, lsb, dst, offset);
    }

    private long nextWords(ThreadState ts) {
      long rand50 = ts.csprng.nextLong() & RANDOM_50_MASK;
      acquireSlot(ts);
      return rand50;
    }

    private void acquireSlot(ThreadState ts) {
      // Uncontended fast path: single CAS, zero publication overhead when single-threaded
      if ((long) LOCK.getOpaque(this) == 0L && LOCK.compareAndSet(this, 0L, 1L)) {
        int err;
        try {
          err = allocateOwnLocked(ts);
          if (everContended) {
            // Isolate combiner exceptions so the fast-path caller's already-allocated slot succeeds
            try {
              combinePassesLocked(ts.csprng);
            } catch (RuntimeException ignored) {
              // Waiters remain WAITING and will retry with the next combiner
            }
          }
        } finally {
          LOCK.setRelease(this, 0L);
        }
        if (err != ERR_NONE) {
          throwSlotError(err);
        }
        return;
      }

      if (!everContended) {
        everContended = true;
      }

      // Contended path: claim one reusable slot from the fixed 64-slot pool (FREE -> WAITING).
      // Ownership invariant: req is released to FREE EXACTLY ONCE on every path — either under
      // exclusive lock ownership if combinePassesLocked throws, or once after reading the served
      // result and strictly BEFORE throwing any slot error (preventing ABA double-free).
      SlotRequest req = claimFreeSlot(ts);
      int spins = 0;
      while ((int) REQ_STATE.getAcquire(req) == WAITING) {
        if ((long) LOCK.getOpaque(this) == 0L && LOCK.compareAndSet(this, 0L, 1L)) {
          try {
            combinePassesLocked(ts.csprng);
          } catch (Throwable t) {
            // Exclusive lock + exclusive slot owner: safe to release req whether WAITING or DONE
            REQ_STATE.setRelease(req, FREE);
            throw t;
          } finally {
            LOCK.setRelease(this, 0L);
          }
        } else if (++spins < SPINS_BEFORE_YIELD) {
          Thread.onSpinWait();
        } else {
          spins = 0;
          Thread.yield();
        }
      }

      int err = req.error;
      long assignedTs = req.slotTs;
      int assignedCnt = req.slotCnt;
      // Release slot back to pool ONCE, strictly after reading result fields and before throwing
      REQ_STATE.setRelease(req, FREE);

      if (err != ERR_NONE) {
        throwSlotError(err);
      }
      ts.slotTs = assignedTs;
      ts.slotCnt = assignedCnt;
    }

    /** Package-private diagnostic helper for structural slot-pool hygiene tests. */
    int countNonFreeSlots() {
      int nonFree = 0;
      for (SlotRequest r : slots) {
        if ((int) REQ_STATE.getAcquire(r) != FREE) {
          nonFree++;
        }
      }
      return nonFree;
    }

    private SlotRequest claimFreeSlot(ThreadState ts) {
      int start = ts.preferredSlot;
      int spins = 0;
      while (true) {
        for (int probe = 0; probe < SLOT_COUNT; probe++) {
          int idx = (start + probe) & SLOT_MASK;
          SlotRequest candidate = slots[idx];
          if ((int) REQ_STATE.getOpaque(candidate) == FREE
              && REQ_STATE.compareAndSet(candidate, FREE, WAITING)) {
            ts.preferredSlot = idx;
            return candidate;
          }
        }
        if (++spins < SPINS_BEFORE_YIELD) {
          Thread.onSpinWait();
        } else {
          spins = 0;
          Thread.yield();
        }
      }
    }

    private static void throwSlotError(int err) {
      if (err == ERR_CLOCK) {
        throw new IllegalStateException("Clock exceeds 48-bit UUIDv7 timestamp range");
      }
      throw new IllegalStateException("UUIDv7 48-bit timestamp exhausted");
    }

    /** Allocates one slot for the fast-path lock holder. Caller holds {@code lock}. */
    private int allocateOwnLocked(ThreadState ts) {
      long rawNow = clockMillis.getAsLong();
      if (rawNow > UuidV7Order.MAX_TIMESTAMP) {
        return ERR_CLOCK;
      }
      long now = Math.max(0L, rawNow);

      if (now > lastTimestamp) {
        int nextSeed = ts.csprng.nextInt() & SEED_MASK;
        lastTimestamp = now;
        counter = nextSeed;
      } else if (counter < MAX_COUNTER) {
        counter++;
      } else if (lastTimestamp == UuidV7Order.MAX_TIMESTAMP) {
        return ERR_EXHAUSTED;
      } else {
        int nextSeed = ts.csprng.nextInt() & SEED_MASK;
        lastTimestamp++;
        counter = nextSeed;
      }
      ts.slotTs = lastTimestamp;
      ts.slotCnt = counter;
      return ERR_NONE;
    }

    /**
     * Runs up to {@value #MAX_COMBINE_PASSES} flat-combining passes while holding {@code lock}.
     *
     * <p>Commits {@code (lastTimestamp, counter)} BEFORE publishing each waiter's {@code DONE}
     * transition so even a mid-batch cipher/seed exception can never cause an already-handed-out
     * slot to be forgotten or reissued.
     */
    private void combinePassesLocked(AesCtrCsprng combinerRng) {
      SlotRequest[] pool = this.slots;
      SlotRequest[] batch = this.scratchBatch;

      for (int pass = 0; pass < MAX_COMBINE_PASSES; pass++) {
        // Phase 1: Snapshot all currently overlapping WAITING slots
        int n = 0;
        for (int i = 0; i < SLOT_COUNT; i++) {
          SlotRequest r = pool[i];
          if ((int) REQ_STATE.getAcquire(r) == WAITING) {
            batch[n++] = r;
          }
        }
        if (n == 0) {
          return;
        }

        // Phase 2: Read clock ONCE strictly inside every snapshotted waiter's invocation interval
        long rawNow = clockMillis.getAsLong();
        if (rawNow > UuidV7Order.MAX_TIMESTAMP) {
          for (int i = 0; i < n; i++) {
            SlotRequest r = batch[i];
            batch[i] = null;
            r.error = ERR_CLOCK;
            REQ_STATE.setRelease(r, DONE);
          }
          continue;
        }
        long now = Math.max(0L, rawNow);

        // Phase 3: Commit each slot to (lastTimestamp, counter) BEFORE waking its waiter
        for (int i = 0; i < n; i++) {
          SlotRequest r = batch[i];
          batch[i] = null;

          if (now > lastTimestamp) {
            int nextSeed = combinerRng.nextInt() & SEED_MASK;
            lastTimestamp = now;
            counter = nextSeed;
            r.slotTs = lastTimestamp;
            r.slotCnt = counter;
            r.error = ERR_NONE;
          } else if (counter < MAX_COUNTER) {
            counter++;
            r.slotTs = lastTimestamp;
            r.slotCnt = counter;
            r.error = ERR_NONE;
          } else if (lastTimestamp == UuidV7Order.MAX_TIMESTAMP) {
            r.error = ERR_EXHAUSTED;
          } else {
            int nextSeed = combinerRng.nextInt() & SEED_MASK;
            lastTimestamp++;
            counter = nextSeed;
            r.slotTs = lastTimestamp;
            r.slotCnt = counter;
            r.error = ERR_NONE;
          }
          REQ_STATE.setRelease(r, DONE);
        }
      }
    }

    /**
     * Writes 36 canonical lowercase ASCII UUID bytes into {@code dst[offset .. offset + 35]} in 5
     * little-endian {@link VarHandle} stores (4 {@code long}s + 1 {@code int}) with zero heap
     * allocation.
     */
    static void formatAsciiSwar(long msb, long lsb, byte[] dst, int offset) {
      int[] hp = HEX_PAIRS;

      long m7 = hp[(int) (msb >>> 56)];
      long m6 = hp[(int) ((msb >>> 48) & 0xFF)];
      long m5 = hp[(int) ((msb >>> 40) & 0xFF)];
      long m4 = hp[(int) ((msb >>> 32) & 0xFF)];
      long m3 = hp[(int) ((msb >>> 24) & 0xFF)];
      long m2 = hp[(int) ((msb >>> 16) & 0xFF)];
      long m1 = hp[(int) ((msb >>> 8) & 0xFF)];
      long m0 = hp[(int) (msb & 0xFF)];

      long l7 = hp[(int) (lsb >>> 56)];
      long l6 = hp[(int) ((lsb >>> 48) & 0xFF)];
      long l5 = hp[(int) ((lsb >>> 40) & 0xFF)];
      long l4 = hp[(int) ((lsb >>> 32) & 0xFF)];
      long l3 = hp[(int) ((lsb >>> 24) & 0xFF)];
      long l2 = hp[(int) ((lsb >>> 16) & 0xFF)];
      int l1 = hp[(int) ((lsb >>> 8) & 0xFF)];
      int l0 = hp[(int) (lsb & 0xFF)];

      long w0 = m7 | (m6 << 16) | (m5 << 32) | (m4 << 48);
      long w1 = ((long) '-') | (m3 << 8) | (m2 << 24) | (((long) '-') << 40) | (m1 << 48);
      long w2 = m0 | (((long) '-') << 16) | (l7 << 24) | (l6 << 40) | (((long) '-') << 56);
      long w3 = l5 | (l4 << 16) | (l3 << 32) | (l2 << 48);
      int w4 = l1 | (l0 << 16);

      LE_LONG.set(dst, offset, w0);
      LE_LONG.set(dst, offset + 8, w1);
      LE_LONG.set(dst, offset + 16, w2);
      LE_LONG.set(dst, offset + 24, w3);
      LE_INT.set(dst, offset + 32, w4);
    }

    private static final class ThreadState {
      final AesCtrCsprng csprng = new AesCtrCsprng();
      int preferredSlot = csprng.nextInt() & SLOT_MASK;
      long slotTs;
      int slotCnt;
    }

    /** Best-effort padded reusable publication slot (fills 4-byte header gap before left pad). */
    private abstract static class SlotRequestPadLeft {
      @SuppressWarnings("unused")
      int pGap;

      @SuppressWarnings("unused")
      long p0, p1, p2, p3, p4, p5, p6, p7;
    }

    private abstract static class SlotRequestState extends SlotRequestPadLeft {
      long slotTs;
      int slotCnt;
      int error;

      @SuppressWarnings("unused")
      volatile int state; // FREE = 0, WAITING = 1, DONE = 2

      @SuppressWarnings("unused")
      int sGap;
    }

    private static final class SlotRequest extends SlotRequestState {
      @SuppressWarnings("unused")
      long q0, q1, q2, q3, q4, q5, q6, q7;
    }

    /**
     * Thread-local AES-256-CTR CSPRNG with periodic 4 MiB rekeying and best-effort key wiping.
     *
     * <p>Seeded from OS entropy via {@link SecureRandom}. Uses HotSpot's AES-NI/VAES hardware
     * intrinsics to fill a 16 KiB buffer; at the start of every 256th refill (every 4 MiB of
     * keystream), rotates the AES-256 key and 128-bit IV from the first 48 keystream bytes and
     * zeroes the temporary arrays and reserved header bytes (best-effort erasure under JVM
     * semantics).
     */
    static final class AesCtrCsprng {
      static final int BUF_SIZE = ZERO_BLOCK.length; // 16,384 bytes (2,048 longs)
      static final int REKEY_KEY_BYTES = 32; // AES-256
      static final int REKEY_IV_BYTES = 16; // 128-bit CTR IV
      static final int REKEY_HEADER = REKEY_KEY_BYTES + REKEY_IV_BYTES; // 48 bytes (8-aligned)
      static final int REFILLS_PER_REKEY = 256; // rekey at start of refill 256 (after 255 buffers)

      private final Cipher cipher;
      private final byte[] buf = new byte[BUF_SIZE];
      private int pos = BUF_SIZE;
      private int refillsUntilRekey = REFILLS_PER_REKEY;

      AesCtrCsprng() {
        this(new SecureRandom());
      }

      AesCtrCsprng(SecureRandom seedRng) {
        byte[] key = new byte[REKEY_KEY_BYTES];
        byte[] iv = new byte[REKEY_IV_BYTES];
        try {
          seedRng.nextBytes(key);
          seedRng.nextBytes(iv);
          this.cipher = Cipher.getInstance("AES/CTR/NoPadding");
          initCipher(key, iv);
        } catch (GeneralSecurityException e) {
          throw new IllegalStateException("AES/CTR/NoPadding unavailable", e);
        } finally {
          Arrays.fill(key, (byte) 0);
          Arrays.fill(iv, (byte) 0);
        }
      }

      /** Package-private constructor for deterministic rekey / stream equivalence tests. */
      AesCtrCsprng(byte[] initialKey, byte[] initialIv) {
        try {
          this.cipher = Cipher.getInstance("AES/CTR/NoPadding");
          initCipher(initialKey, initialIv);
        } catch (GeneralSecurityException e) {
          throw new IllegalStateException("AES/CTR/NoPadding unavailable", e);
        }
      }

      long nextLong() {
        if (pos > BUF_SIZE - 8) {
          refill();
        }
        long v = (long) LE_LONG.get(buf, pos);
        pos += 8;
        return v;
      }

      int nextInt() {
        if (pos > BUF_SIZE - 4) {
          refill();
        }
        int v = (int) LE_INT.get(buf, pos);
        pos += 4;
        return v;
      }

      private void refill() {
        try {
          int written = cipher.update(ZERO_BLOCK, 0, BUF_SIZE, buf, 0);
          if (written != BUF_SIZE) {
            throw new IllegalStateException("Short AES-CTR refill: " + written);
          }
          if (--refillsUntilRekey <= 0) {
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
            pos = 0;
          }
        } catch (GeneralSecurityException e) {
          throw new IllegalStateException("AES-CTR CSPRNG refill failed", e);
        }
      }

      private void initCipher(byte[] key, byte[] iv) throws GeneralSecurityException {
        cipher.init(Cipher.ENCRYPT_MODE, new SecretKeySpec(key, "AES"), new IvParameterSpec(iv));
      }
    }
  }
}
