/*
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.entries.epoch_chain;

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
 * UUIDv7 generator built on a chain of epochs. An ID costs its caller no atomic read-modify-write
 * in an epoch it owns and one fetch-and-add in a shared epoch. Changing epoch, normally once or
 * twice per millisecond, costs a compare-and-set.
 *
 * <pre>
 * MSB: [48-bit unix_ts_ms] [ver=0111] [counter bits 25..14]
 * LSB: [var=10] [counter bits 13..0] [48-bit CSPRNG]
 * </pre>
 *
 * <h2>Protocol</h2>
 *
 * <p>{@code current} points to the newest {@link Epoch}. An epoch fixes a timestamp and carries a
 * counter. It is one of two kinds, which use disjoint halves of the 26-bit counter range:
 *
 * <ul>
 *   <li><b>owned</b> (top counter bit 0): only the thread that installed it issues from it, with a
 *       plain load and store.
 *   <li><b>shared</b> (top counter bit 1): any thread issues from it, with {@code getAndAdd}.
 * </ul>
 *
 * <p>Every call reads {@code current}, then the clock. If the clock is ahead of the epoch, the call
 * installs an owned epoch at the clock's time. If the epoch is owned by another thread, the call
 * installs a shared epoch at the <em>same</em> timestamp. If a shared epoch runs out of counters,
 * the next epoch is one logical millisecond later. Successors are installed by compare-and-set, so
 * epochs form a chain strictly ordered by (timestamp, kind).
 *
 * <h2>Why this is linearizable</h2>
 *
 * <p>Let call A return before call B starts. A's epoch was in the chain when A returned, and {@code
 * current} only moves forward, so B issues from A's epoch or a later one.
 *
 * <ul>
 *   <li>Later epoch: B's (timestamp, kind) is greater, hence so is its UUID.
 *   <li>Same epoch: its counter is advanced either by one thread in program order or by atomic
 *       fetch-and-add, so B's counter value is greater.
 * </ul>
 *
 * <p>An owner may be overtaken: another thread installs a successor and returns from it while the
 * owner is still finishing a call in the old epoch. That is harmless. The owner's call began before
 * the successor was installed, so it overlaps every call that has used the successor and may order
 * before them, and the owner's next call reads {@code current} again and sees the successor. This
 * is why an owner needs no fence, handshake or timeout. {@code formal/epoch_chain/EpochChain.tla}
 * checks this exhaustively for two threads making two calls each and three threads making one,
 * under sequential consistency and with scaled-down field widths, with the owner's load and store
 * as separate steps.
 *
 * <p>Nothing here waits for another thread: a failed compare-and-set means some other call
 * installed an epoch. Correctness does not depend on timing, or on any clock being coherent
 * between cores.
 */
public final class EpochChainFactory implements UuidV7Factory {

  @Override
  public UuidV7Generator create(LongSupplier clockMillis) {
    return new Generator(clockMillis);
  }

  /** Counters available to each kind of epoch. */
  private static final int KIND_SIZE = 1 << 25;

  /**
   * Epochs start at a random offset in the lower half of their range, so at least 2^24 (16.7
   * million) IDs fit in one millisecond before the timestamp has to run ahead of the clock.
   */
  private static final int SEED_MASK = (KIND_SIZE >>> 1) - 1;

  private static final long VERSION_7 = 0x7000L;
  private static final long VARIANT_RFC9562 = 0x8000_0000_0000_0000L;
  private static final int COUNTER_LO_BITS = 14;
  private static final int COUNTER_LO_MASK = (1 << COUNTER_LO_BITS) - 1;
  private static final int RANDOM_BITS = 48;
  private static final long RANDOM_MASK = (1L << RANDOM_BITS) - 1;

  private static final VarHandle LE_LONG =
      MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
  private static final VarHandle LE_INT =
      MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
  private static final VarHandle CURRENT;
  private static final VarHandle COUNTER;

  /** Two lowercase hex digits per byte value, first digit in the low byte. */
  private static final int[] HEX_PAIRS = new int[256];

  static {
    try {
      MethodHandles.Lookup lookup = MethodHandles.lookup();
      CURRENT = lookup.findVarHandle(Generator.class, "current", Epoch.class);
      COUNTER = lookup.findVarHandle(EpochCounter.class, "counter", long.class);
    } catch (ReflectiveOperationException e) {
      throw new ExceptionInInitializerError(e);
    }
    for (int i = 0; i < 256; i++) {
      HEX_PAIRS[i] = hexDigit(i >>> 4) | hexDigit(i & 0xF) << 8;
    }
  }

  private static int hexDigit(int nibble) {
    return nibble < 10 ? '0' + nibble : 'a' - 10 + nibble;
  }

  // ---------------------------------------------------------------------------------------------
  // Epochs
  // ---------------------------------------------------------------------------------------------

  /** Immutable part of an epoch, read by every caller. */
  private abstract static class EpochHeader {
    final long timestamp;

    /** Owner of an owned epoch, or null for a shared one. */
    final Thread owner;

    /**
     * The owner's state, which spares it a ThreadLocal lookup; null for a shared epoch. If the
     * owner exits and the generator goes idle, this keeps that one thread's state, including its
     * cipher, reachable until the next call.
     */
    final ThreadState ownerState;

    /** First counter value that must not be issued. */
    final long limit;

    /** Upper UUID word with a zero counter. */
    final long msb;

    /** Characters 0..7 of the text form. */
    final long text0;

    /** Characters 8..14 of the text form; the top byte is zero and holds a counter digit. */
    final long text8;

    EpochHeader(long timestamp, Thread owner, ThreadState ownerState, long limit) {
      this.timestamp = timestamp;
      this.owner = owner;
      this.ownerState = ownerState;
      this.limit = limit;
      this.msb = timestamp << 16 | VERSION_7;
      this.text0 = hex8((int) (timestamp >>> 16));
      this.text8 =
          '-'
              | (hex8((int) timestamp << 16) & 0xFFFF_FFFFL) << 8
              | (long) '-' << 40
              | (long) '7' << 48;
    }
  }

  /** Keeps the contended counter off the cache lines (and prefetch pair) of the header. */
  @SuppressWarnings("unused")
  private abstract static class EpochPadding extends EpochHeader {
    long p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, pa, pb, pc, pd, pe, pf;

    EpochPadding(long timestamp, Thread owner, ThreadState ownerState, long limit) {
      super(timestamp, owner, ownerState, limit);
    }
  }

  private abstract static class EpochCounter extends EpochPadding {
    /**
     * Next counter value. Plain access by the owner of an owned epoch and by nobody else;
     * {@code getAndAdd} in a shared epoch. Failed calls push it past {@code limit}, by at most one
     * per concurrent caller: see the terminal case in {@link Generator#advance}.
     */
    long counter;

    EpochCounter(long timestamp, Thread owner, ThreadState ownerState, long limit) {
      super(timestamp, owner, ownerState, limit);
    }
  }

  @SuppressWarnings("unused")
  private static final class Epoch extends EpochCounter {
    long q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, qa, qb, qc, qd, qe, qf;

    /** Placeholder that precedes every valid timestamp and has no counters to give. */
    Epoch() {
      super(-1L, null, null, 0L);
    }

    private Epoch(long timestamp, Thread owner, ThreadState ownerState, long base, int seed) {
      super(timestamp, owner, ownerState, base + KIND_SIZE);
      this.counter = base + (seed & SEED_MASK);
    }

    static Epoch owned(long timestamp, ThreadState state) {
      return new Epoch(timestamp, Thread.currentThread(), state, 0L, state.randomInt());
    }

    static Epoch shared(long timestamp, ThreadState state) {
      return new Epoch(timestamp, null, null, KIND_SIZE, state.randomInt());
    }
  }

  // ---------------------------------------------------------------------------------------------
  // Generator
  // ---------------------------------------------------------------------------------------------

  private static final class Generator implements UuidV7Generator {
    private final LongSupplier clock;
    private final ThreadLocal<ThreadState> threadStates = ThreadLocal.withInitial(ThreadState::new);
    private volatile Epoch current = new Epoch();

    Generator(LongSupplier clock) {
      this.clock = Objects.requireNonNull(clock, "clockMillis");
    }

    // The epoch is read before the clock: a stale epoch is caught by the clock comparison or was
    // superseded during this call, and either is handled below. Random bits are drawn before a
    // counter value is taken, so a failing cipher consumes no slot.

    @Override
    public UUID next() {
      Epoch epoch = current;
      long now = clock.getAsLong();
      long count;
      long random;
      if (now <= epoch.timestamp
          && epoch.owner == Thread.currentThread()
          && (count = epoch.counter) < epoch.limit) {
        random = epoch.ownerState.random48();
        epoch.counter = count + 1;
      } else {
        ThreadState state = stateFor(now);
        random = state.random48();
        epoch = claim(epoch, now, state);
        count = state.claimed;
      }
      return new UUID(
          epoch.msb | count >>> COUNTER_LO_BITS,
          VARIANT_RFC9562 | (count & COUNTER_LO_MASK) << RANDOM_BITS | random);
    }

    @Override
    public void nextAscii(byte[] dst, int offset) {
      Objects.requireNonNull(dst, "dst");
      Objects.checkFromIndexSize(offset, ASCII_LENGTH, dst.length);
      Epoch epoch = current;
      long now = clock.getAsLong();
      long count;
      long random;
      if (now <= epoch.timestamp
          && epoch.owner == Thread.currentThread()
          && (count = epoch.counter) < epoch.limit) {
        random = epoch.ownerState.random48();
        epoch.counter = count + 1;
      } else {
        ThreadState state = stateFor(now);
        random = state.random48();
        epoch = claim(epoch, now, state);
        count = state.claimed;
      }
      writeText(epoch, (int) count, random, dst, offset);
    }

    /** Rejects an out-of-range clock before this call has touched any state at all. */
    private ThreadState stateFor(long now) {
      if (now > UuidV7Order.MAX_TIMESTAMP) {
        throw new IllegalStateException("Clock exceeds 48-bit UUIDv7 timestamp range");
      }
      return threadStates.get();
    }

    /**
     * Takes one counter value when the calling thread does not own a usable epoch. Leaves the value
     * in {@code state.claimed} and returns the epoch it belongs to.
     */
    private Epoch claim(Epoch epoch, long now, ThreadState state) {
      while (true) {
        if (now <= epoch.timestamp && epoch.owner == null) {
          long count = (long) COUNTER.getAndAdd(epoch, 1L);
          if (count < epoch.limit) {
            state.claimed = count;
            return epoch;
          }
        }
        epoch = advance(Math.max(0L, now), state);
        if (epoch.owner != null) {
          state.claimed = epoch.counter++;
          return epoch;
        }
      }
    }

    /**
     * Returns an epoch at or after {@code now} that this thread can issue from: a shared epoch, or
     * an owned epoch that this very call installed and has not used yet.
     */
    private Epoch advance(long now, ThreadState state) {
      while (true) {
        Epoch seen = current;
        Epoch successor;
        if (now > seen.timestamp) {
          successor = Epoch.owned(now, state);
        } else if (seen.owner != null) {
          // Another thread's epoch, or our own with no counters left
          successor = Epoch.shared(seen.timestamp, state);
        } else if ((long) COUNTER.getOpaque(seen) < seen.limit) {
          return seen;
        } else if (seen.timestamp < UuidV7Order.MAX_TIMESTAMP) {
          successor = Epoch.owned(seen.timestamp + 1, state);
        } else {
          // This epoch is never superseded, so undo the increments of failed calls: endless retries
          // must not wrap the counter. Every value at or above the limit is equally unusable.
          COUNTER.setOpaque(seen, seen.limit);
          throw new IllegalStateException("UUIDv7 48-bit timestamp exhausted");
        }
        if (CURRENT.compareAndSet(this, seen, successor)) {
          return successor;
        }
      }
    }
  }

  // ---------------------------------------------------------------------------------------------
  // Encoding
  // ---------------------------------------------------------------------------------------------

  /**
   * Writes the 36 text characters with five stores. Characters 0..14 depend only on the timestamp
   * and come ready-made from the epoch; 15..22 hold the counter; 24..35 are random.
   */
  private static void writeText(Epoch epoch, int count, long random, byte[] dst, int offset) {
    int[] hex = HEX_PAIRS;
    long digit15 = hex[count >>> 22] >>> 8;
    long pair16 = hex[count >>> 14 & 0xFF];
    long pair19 = hex[0x80 | count >>> 8 & 0x3F];
    long pair21 = hex[count & 0xFF];
    LE_LONG.set(dst, offset, epoch.text0);
    LE_LONG.set(dst, offset + 8, epoch.text8 | digit15 << 56);
    LE_LONG.set(
        dst,
        offset + 16,
        pair16 | (long) '-' << 16 | pair19 << 24 | pair21 << 40 | (long) '-' << 56);
    LE_LONG.set(dst, offset + 24, hex8((int) (random >>> 16)));
    LE_INT.set(dst, offset + 32, hex4((int) random));
  }

  /** Eight lowercase hex digits of {@code value}, most significant digit in the low byte. */
  private static long hex8(int value) {
    return hex4(value >>> 16) | (long) hex4(value) << 32;
  }

  /** Four lowercase hex digits of the low 16 bits of {@code value}, in the same order. */
  private static int hex4(int value) {
    return HEX_PAIRS[value >>> 8 & 0xFF] | HEX_PAIRS[value & 0xFF] << 16;
  }

  // ---------------------------------------------------------------------------------------------
  // Randomness
  // ---------------------------------------------------------------------------------------------

  /**
   * One thread's AES-256-CTR keystream for one generator, keyed from {@link SecureRandom}.
   *
   * <p>The keystream is produced {@value #BUFFER_BYTES} bytes at a time and every byte is used at
   * most once. The first 48 bytes of every {@value #REFILLS_PER_KEY}th buffer (about 1 MiB) are not
   * issued but become the new key and IV and are erased from the buffer, so a later key does not
   * reveal output from before the change. Issued bytes stay in the buffer until the next refill,
   * and erasure is best effort, as always on a JVM.
   */
  private static final class ThreadState {
    static final int BUFFER_BYTES = 12_288;
    static final int BYTES_PER_ID = RANDOM_BITS / 8;
    static final int KEY_BYTES = 32;
    static final int IV_BYTES = 16;
    static final int REFILLS_PER_KEY = 86;
    private static final byte[] ZEROS = new byte[BUFFER_BYTES];

    private final Cipher cipher;

    /** Two spare zero bytes let the last 6-byte value be read as a long. */
    private final byte[] buffer = new byte[BUFFER_BYTES + Long.BYTES - BYTES_PER_ID];

    private int position = BUFFER_BYTES;
    private int refillsLeft = REFILLS_PER_KEY;

    /** Second result of {@link Generator#claim}, kept here to avoid an allocation. */
    long claimed;

    ThreadState() {
      byte[] seed = new byte[KEY_BYTES + IV_BYTES];
      new SecureRandom().nextBytes(seed);
      try {
        cipher = Cipher.getInstance("AES/CTR/NoPadding");
        setKey(seed);
      } catch (GeneralSecurityException e) {
        throw new IllegalStateException("AES/CTR/NoPadding unavailable", e);
      }
    }

    long random48() {
      int from = position;
      if (from > BUFFER_BYTES - BYTES_PER_ID) {
        from = refill();
      }
      position = from + BYTES_PER_ID;
      return (long) LE_LONG.get(buffer, from) & RANDOM_MASK;
    }

    int randomInt() {
      return (int) random48();
    }

    /** Replaces the buffer and returns the position of its first usable byte. */
    private int refill() {
      try {
        if (cipher.update(ZEROS, 0, BUFFER_BYTES, buffer, 0) != BUFFER_BYTES) {
          throw new IllegalStateException("Short AES-CTR output");
        }
        if (--refillsLeft > 0) {
          return 0;
        }
        byte[] seed = Arrays.copyOf(buffer, KEY_BYTES + IV_BYTES);
        Arrays.fill(buffer, 0, seed.length, (byte) 0);
        setKey(seed);
        refillsLeft = REFILLS_PER_KEY;
        return seed.length;
      } catch (GeneralSecurityException e) {
        throw new IllegalStateException("AES-CTR refill failed", e);
      }
    }

    private void setKey(byte[] seed) throws GeneralSecurityException {
      try {
        cipher.init(
            Cipher.ENCRYPT_MODE,
            new SecretKeySpec(seed, 0, KEY_BYTES, "AES"),
            new IvParameterSpec(seed, KEY_BYTES, IV_BYTES));
      } finally {
        Arrays.fill(seed, (byte) 0);
      }
    }
  }
}
