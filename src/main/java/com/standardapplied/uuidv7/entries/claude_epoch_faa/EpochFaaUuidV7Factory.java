/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.entries.claude_epoch_faa;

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
 * Lock-free UUIDv7 generator: one fetch-and-add per ID on a per-millisecond epoch object.
 *
 * <pre>
 * MSB (64 bits): [48-bit unix_ts_ms] [4-bit ver=0111] [counter bits 41..30]
 * LSB (64 bits): [2-bit var=10]      [counter bits 29..0] [32-bit CSPRNG]
 * </pre>
 *
 * <h2>Slot allocation</h2>
 *
 * An {@link Epoch} pairs an immutable timestamp with a counter that starts at a random 41-bit seed
 * (guard bit 0). {@code current} only ever moves, by CAS, to an epoch with a strictly larger
 * timestamp. Every call reads the clock itself, then reads {@code current}; if the epoch is not
 * behind the clock, the call takes a slot with one {@code getAndAdd}.
 *
 * <p>Reading {@code current} and incrementing its counter are separate steps, yet the result is
 * linearizable. Suppose call A returns before call B starts, and they used epochs Ea and Eb. B reads
 * {@code current} after A did, so Eb is Ea or a successor. If a successor, B's timestamp is larger;
 * if the same, B's fetch-and-add is later and its counter is larger. A thread that stalls between
 * the two steps can receive a slot in a superseded epoch, but its call then overlaps every call
 * that used a newer epoch, so either order is legal. {@code formal/claude_epoch_faa/EpochFaa.tla}
 * models exactly these steps.
 *
 * <h2>ASCII</h2>
 *
 * With 32 random bits, the first 24 output bytes depend only on the timestamp and counter bits
 * 41..16. Each thread caches them as three longs and formats only the last 12 digits per call.
 */
public final class EpochFaaUuidV7Factory implements UuidV7Factory {

  @Override
  public UuidV7Generator create(LongSupplier clockMillis) {
    return new Generator(clockMillis);
  }

  // Padding is 128 bytes: the Apple Silicon line size, and an adjacent-line prefetch pair on x86.
  // Superclass fields are laid out before subclass fields, which fixes the order.

  private abstract static class EpochTimestamp {
    final long timestamp;

    EpochTimestamp(long timestamp) {
      this.timestamp = timestamp;
    }
  }

  @SuppressWarnings("unused")
  private abstract static class EpochPad extends EpochTimestamp {
    long p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, pa, pb, pc, pd, pe, pf;

    EpochPad(long timestamp) {
      super(timestamp);
    }
  }

  private abstract static class EpochCounter extends EpochPad {
    volatile long nextCounter;

    EpochCounter(long timestamp, long seed) {
      super(timestamp);
      this.nextCounter = seed;
    }
  }

  /** Counter space of one logical millisecond. */
  @SuppressWarnings("unused")
  private static final class Epoch extends EpochCounter {
    long q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, qa, qb, qc, qd, qe, qf;

    Epoch(long timestamp, long seed) {
      super(timestamp, seed);
    }
  }

  static final class Generator implements UuidV7Generator {
    static final long MAX_COUNTER = (1L << 42) - 1;
    private static final long SEED_MASK = (1L << 41) - 1;
    private static final long VERSION_7 = 0x7000L;
    private static final long VARIANT_RFC9562 = 0x8000_0000_0000_0000L;

    private static final VarHandle CURRENT;
    private static final VarHandle NEXT_COUNTER;

    static {
      try {
        MethodHandles.Lookup lookup = MethodHandles.lookup();
        CURRENT = lookup.findVarHandle(Generator.class, "current", Epoch.class);
        NEXT_COUNTER = lookup.findVarHandle(EpochCounter.class, "nextCounter", long.class);
      } catch (ReflectiveOperationException e) {
        throw new ExceptionInInitializerError(e);
      }
    }

    private final LongSupplier clockMillis;
    private final ThreadLocal<ThreadState> threadState = ThreadLocal.withInitial(ThreadState::new);

    /**
     * State of an early {@code nextAscii} caller, letting that thread skip the ThreadLocal lookup.
     * The race on this field is benign: {@code owner} is final, and only the owner uses the rest.
     * It is not rewritten once seen non-null, so other threads read it without contention.
     */
    private ThreadState firstState;

    /** Timestamp -1 is behind every clamped clock value, so the first call installs an epoch. */
    private volatile Epoch current = new Epoch(-1L, 0L);

    Generator(LongSupplier clockMillis) {
      this.clockMillis = Objects.requireNonNull(clockMillis, "clockMillis");
    }

    @Override
    public UUID next() {
      ThreadState state = threadState.get();
      // Drawn first so that a failing cipher cannot consume a slot.
      long random = state.nextInt() & 0xFFFF_FFFFL;
      long counter = allocate(state);
      return new UUID(msb(state.slotTimestamp, counter), lsb(counter, random));
    }

    @Override
    public void nextAscii(byte[] dst, int offset) {
      Objects.requireNonNull(dst, "dst");
      Objects.checkFromIndexSize(offset, ASCII_LENGTH, dst.length);
      ThreadState first = firstState;
      ThreadState state =
          first != null && first.owner == Thread.currentThread() ? first : lookUpState();
      long random = state.nextInt() & 0xFFFF_FFFFL;
      long counter = allocate(state);
      state.ascii.format(
          msb(state.slotTimestamp, counter), lsb(counter, random), dst, offset);
    }

    private ThreadState lookUpState() {
      ThreadState state = threadState.get();
      if (firstState == null) {
        firstState = state;
      }
      return state;
    }

    static long msb(long timestamp, long counter) {
      return (timestamp << 16) | VERSION_7 | (counter >>> 30);
    }

    static long lsb(long counter, long random) {
      return VARIANT_RFC9562 | ((counter & 0x3FFF_FFFFL) << 32) | random;
    }

    /** Takes the next slot. Returns its counter and leaves its timestamp in {@code state}. */
    private long allocate(ThreadState state) {
      long raw = clockMillis.getAsLong();
      if (raw > UuidV7Order.MAX_TIMESTAMP) {
        throw new IllegalStateException("Clock exceeds 48-bit UUIDv7 timestamp range: " + raw);
      }
      long now = Math.max(0L, raw);
      while (true) {
        Epoch epoch = current;
        long timestamp = epoch.timestamp;
        if (now <= timestamp) {
          long counter = (long) NEXT_COUNTER.getAndAdd(epoch, 1L);
          if (counter <= MAX_COUNTER) {
            state.slotTimestamp = timestamp;
            return counter;
          }
          // Overshooting is harmless: nextCounter stays above MAX_COUNTER, so the epoch stays full.
          if (timestamp == UuidV7Order.MAX_TIMESTAMP) {
            throw new IllegalStateException("UUIDv7 48-bit timestamp exhausted");
          }
          advance(epoch, timestamp + 1, state);
        } else {
          advance(epoch, now, state);
        }
      }
    }

    /** Replaces {@code from}. Losing the race is fine: the caller re-reads {@code current}. */
    private void advance(Epoch from, long timestamp, ThreadState state) {
      long seed = state.nextLong() & SEED_MASK;
      if (current == from) {
        CURRENT.compareAndSet(this, from, new Epoch(timestamp, seed));
      }
    }
  }

  /** Lowercase hex formatter that remembers the first 24 bytes of the last UUID it wrote. */
  static final class AsciiFormatter {
    private static final VarHandle LE_LONG =
        MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LE_INT =
        MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);

    private long cachedMsb;
    private long cachedLsbHigh = -1L; // never equal to an lsb >>> 48
    private long prefix0;
    private long prefix1;
    private long prefix2;

    void format(long msb, long lsb, byte[] dst, int offset) {
      if (msb != cachedMsb || (lsb >>> 48) != cachedLsbHigh) {
        cachePrefix(msb, lsb >>> 48);
      }
      LE_LONG.set(dst, offset, prefix0);
      LE_LONG.set(dst, offset + 8, prefix1);
      LE_LONG.set(dst, offset + 16, prefix2);
      LE_LONG.set(dst, offset + 24, hex8(lsb >>> 16));
      LE_INT.set(dst, offset + 32, (int) (hex8(lsb) >>> 32));
    }

    private void cachePrefix(long msb, long lsbHigh) {
      long low = hex8(msb); // time_mid (4 digits), then version and rand_a (4 digits)
      long dash = '-';
      prefix0 = hex8(msb >>> 32);
      prefix1 = dash | ((low & 0xFFFF_FFFFL) << 8) | (dash << 40) | ((low >>> 32) << 48);
      prefix2 = (low >>> 48) | (dash << 16) | ((hex8(lsbHigh) >>> 32) << 24) | (dash << 56);
      cachedMsb = msb;
      cachedLsbHigh = lsbHigh;
    }

    /** Eight lowercase hex digits of the low 32 bits of {@code v}, first digit in the low byte. */
    static long hex8(long v) {
      long x = Integer.reverseBytes((int) v) & 0xFFFF_FFFFL;
      x = (x | (x << 16)) & 0x0000_FFFF_0000_FFFFL;
      x = (x | (x << 8)) & 0x00FF_00FF_00FF_00FFL;
      // Each 16-bit lane holds one byte; its high nibble is the earlier (lower-addressed) digit.
      x = ((x >>> 4) | (x << 8)) & 0x0F0F_0F0F_0F0F_0F0FL;
      long letters = ((x + 0x0606_0606_0606_0606L) >>> 4) & 0x0101_0101_0101_0101L;
      return x + 0x3030_3030_3030_3030L + letters * ('a' - '0' - 10);
    }
  }

  // Thread states are written on every call and may become heap neighbours after a GC copy.

  @SuppressWarnings("unused")
  private abstract static class ThreadStatePad {
    long p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, pa, pb, pc, pd, pe, pf;
  }

  /**
   * Per-thread scratch and CSPRNG: AES-256-CTR keystream, keyed from OS entropy, with the key and IV
   * replaced from the keystream itself every {@value #REFILLS_PER_KEY} refills (1 MiB).
   */
  private abstract static class ThreadStateFields extends ThreadStatePad {
    private static final int BUFFER_BYTES = 8192;
    private static final int KEY_BYTES = 32;
    private static final int SEED_BYTES = KEY_BYTES + 16; // key, then CTR IV
    private static final int REFILLS_PER_KEY = 128;
    private static final byte[] ZEROS = new byte[BUFFER_BYTES];
    private static final VarHandle INT_VIEW =
        MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);

    final Thread owner = Thread.currentThread();
    final AsciiFormatter ascii = new AsciiFormatter();
    long slotTimestamp;

    private final Cipher cipher;
    private final byte[] buffer = new byte[BUFFER_BYTES];
    private int position = BUFFER_BYTES;
    private int refillsLeft = REFILLS_PER_KEY;

    ThreadStateFields() {
      byte[] seed = new byte[SEED_BYTES];
      new SecureRandom().nextBytes(seed);
      try {
        cipher = Cipher.getInstance("AES/CTR/NoPadding");
        rekey(seed);
      } catch (GeneralSecurityException e) {
        throw new IllegalStateException("AES/CTR/NoPadding unavailable", e);
      }
    }

    final int nextInt() {
      int at = position;
      if (at == BUFFER_BYTES) {
        at = refill();
      }
      position = at + 4;
      return (int) INT_VIEW.get(buffer, at);
    }

    final long nextLong() {
      return ((long) nextInt() << 32) | (nextInt() & 0xFFFF_FFFFL);
    }

    /** Overwrites the consumed buffer and returns the first usable position. */
    private int refill() {
      try {
        if (cipher.update(ZEROS, 0, BUFFER_BYTES, buffer, 0) != BUFFER_BYTES) {
          throw new IllegalStateException("Short AES-CTR refill");
        }
        if (--refillsLeft > 0) {
          return 0;
        }
        // These bytes become the next key and IV, so they must never be handed out.
        byte[] seed = Arrays.copyOf(buffer, SEED_BYTES);
        Arrays.fill(buffer, 0, SEED_BYTES, (byte) 0);
        rekey(seed);
        refillsLeft = REFILLS_PER_KEY;
        return SEED_BYTES;
      } catch (GeneralSecurityException e) {
        throw new IllegalStateException("AES-CTR refill failed", e);
      }
    }

    /** Installs key and IV from {@code seed}, then wipes it (best effort on a JVM). */
    private void rekey(byte[] seed) throws GeneralSecurityException {
      cipher.init(
          Cipher.ENCRYPT_MODE,
          new SecretKeySpec(seed, 0, KEY_BYTES, "AES"),
          new IvParameterSpec(seed, KEY_BYTES, SEED_BYTES - KEY_BYTES));
      Arrays.fill(seed, (byte) 0);
    }
  }

  @SuppressWarnings("unused")
  private static final class ThreadState extends ThreadStateFields {
    long q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, qa, qb, qc, qd, qe, qf;
  }
}
