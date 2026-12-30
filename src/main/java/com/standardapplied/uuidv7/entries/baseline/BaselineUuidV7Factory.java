/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.entries.baseline;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import java.security.SecureRandom;
import java.util.Objects;
import java.util.UUID;
import java.util.function.IntSupplier;
import java.util.function.LongSupplier;

/**
 * SAIL Baseline UUIDv7 implementation — clean, idiomatic RFC 9562 reference with a companion
 * bounded TLA+ model ({@code formal/tla/UuidV7.tla}).
 *
 * <p>Bit layout (RFC 9562 §5.7 + §6.2 Method 1 dedicated 24-bit counter):
 *
 * <pre>
 * MSB (64 bits): [48-bit unix_ts_ms] [4-bit ver=0111] [12-bit counter_hi]
 * LSB (64 bits): [2-bit var=10]      [12-bit counter_lo] [50-bit CSPRNG]
 * </pre>
 *
 * <p>Design notes:
 *
 * <ul>
 *   <li><strong>24-bit monotonic counter (RFC 9562 §6.2 Method 1):</strong> 12 bits in {@code
 *       rand_a} + top 12 bits of {@code rand_b}. On every fresh logical millisecond, initialized with
 *       a {@code 0} MSB guard bit and 23 CSPRNG bits, guaranteeing at least 8,388,609 IDs per
 *       millisecond before counter rollover (with up to 16,777,216 IDs/ms). Note: consecutive IDs
 *       within the same millisecond increment the counter by 1, so per-ms volume is visible in the
 *       counter field; UUIDv7 identifiers are not bearer secrets (RFC 9562 §8).
 *   <li><strong>50 bits of fresh CSPRNG per ID:</strong> exceeds this challenge's 32-bit fresh
 *       CSPRNG rule; the first UUID of a fresh logical millisecond combines 23 seed bits and 50
 *       suffix bits of CSPRNG output.
 *   <li><strong>Global real-time linearizability:</strong> {@code (lastTimestamp, counter)} is
 *       updated atomically under a monitor with exception-atomic commits (seed computed before
 *       mutating state). The trailing 50 random bits are drawn outside the monitor without
 *       affecting canonical 128-bit ordering.
 *   <li><strong>Clock-fault policy:</strong> negative pre-1970 timestamps clamp to {@code 0},
 *       backward clock steps preserve monotonicity via the counter, counter exhaustion advances
 *       the logical timestamp by 1 ms (RFC 9562 §6.2), and timestamps above {@code 2^48 - 1} or
 *       exhaustion at {@code (2^48 - 1, 2^24 - 1)} throw {@link IllegalStateException} without
 *       mutating state.
 * </ul>
 *
 * <p>Intentionally uses idiomatic {@link SecureRandom} (note: its internal monitor serializes
 * concurrent callers), {@code synchronized}, and the default {@code UUID.toString()} ASCII path to
 * provide an honest, readable baseline.
 */
public final class BaselineUuidV7Factory implements UuidV7Factory {

  @Override
  public UuidV7Generator create(LongSupplier clockMillis) {
    SecureRandom random = new SecureRandom();
    return new BaselineUuidV7Generator(clockMillis, random::nextInt, random::nextLong);
  }

  /** Package-private hook for deterministic unit tests (rollover, exhaustion, fault atomicity). */
  static UuidV7Generator createDeterministic(
      LongSupplier clockMillis, IntSupplier seedSource, LongSupplier random50Source) {
    return new BaselineUuidV7Generator(clockMillis, seedSource, random50Source);
  }

  /** Clean, readable baseline generator. */
  public static final class BaselineUuidV7Generator implements UuidV7Generator {

    static final int COUNTER_BITS = 24;
    static final int MAX_COUNTER = (1 << COUNTER_BITS) - 1; // 0x00FF_FFFF (16,777,215)
    static final int SEED_MASK = (1 << (COUNTER_BITS - 1)) - 1; // 0x007F_FFFF (guard bit = 0)
    static final long VERSION_7 = 0x7000L;
    static final long VARIANT_RFC9562 = 0x8000_0000_0000_0000L;
    static final long RANDOM_50_MASK = 0x0003_FFFF_FFFF_FFFFL;

    private final LongSupplier clockMillis;
    private final IntSupplier seedSource;
    private final LongSupplier random50Source;

    // Guarded by `this`
    private long lastTimestamp = -1L;
    private int counter = 0;

    BaselineUuidV7Generator(
        LongSupplier clockMillis, IntSupplier seedSource, LongSupplier random50Source) {
      this.clockMillis = Objects.requireNonNull(clockMillis, "clockMillis");
      this.seedSource = Objects.requireNonNull(seedSource, "seedSource");
      this.random50Source = Objects.requireNonNull(random50Source, "random50Source");
    }

    @Override
    public UUID next() {
      long rawNow = clockMillis.getAsLong();
      if (rawNow > UuidV7Order.MAX_TIMESTAMP) {
        throw new IllegalStateException("Clock exceeds 48-bit UUIDv7 timestamp range: " + rawNow);
      }
      long now = Math.max(0L, rawNow);

      // Draw trailing 50 random bits BEFORE mutating shared state so a random-provider failure
      // cannot advance (lastTimestamp, counter) and leave a consumed slot behind.
      long rand50 = random50Source.getAsLong() & RANDOM_50_MASK;

      long ts;
      int cnt;
      synchronized (this) {
        if (now > lastTimestamp) {
          int nextSeed = seedSource.getAsInt() & SEED_MASK;
          lastTimestamp = now;
          counter = nextSeed;
        } else if (counter < MAX_COUNTER) {
          counter++;
        } else {
          if (lastTimestamp == UuidV7Order.MAX_TIMESTAMP) {
            throw new IllegalStateException("UUIDv7 48-bit timestamp exhausted");
          }
          int nextSeed = seedSource.getAsInt() & SEED_MASK;
          lastTimestamp++;
          counter = nextSeed;
        }
        ts = lastTimestamp;
        cnt = counter;
      }

      long msb = (ts << 16) | VERSION_7 | ((cnt >>> 12) & 0xFFFL);
      long lsb = VARIANT_RFC9562 | (((long) (cnt & 0xFFF)) << 50) | rand50;
      return new UUID(msb, lsb);
    }
  }
}
