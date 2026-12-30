/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import java.util.Arrays;
import java.util.UUID;
import java.util.concurrent.atomic.AtomicLong;

/**
 * Layer 2: Adversarial clock chaos — epoch 0, pre-1970 negatives (including {@code Long.MIN_VALUE}),
 * frozen clocks, backward NTP rollbacks, signed-MSB {@code 2^47} boundary crossing, forward leaps,
 * oscillating jitter, {@code 2^48 - 1} boundary, and above-maximum clock rejection with recovery.
 */
public final class ClockChaosSuite {

  private ClockChaosSuite() {}

  public static void verify(UuidV7Factory factory) {
    verifyEpochZeroStart(factory);
    verifyPreEpochNegativeClock(factory);
    verifyFrozenClock(factory);
    verifyBackwardClockJumps(factory);
    verifyBit63SignedBoundaryCrossing(factory);
    verifyForwardLeapAndOscillation(factory);
    verifyMaxTimestampAndRejectionRecovery(factory);
  }

  private static void verifyEpochZeroStart(UuidV7Factory factory) {
    UuidV7Generator gen = factory.create(() -> 0L);
    UUID first = gen.next();
    StructureSuite.assertValidV7(first, "epoch-zero #0");
    if (UuidV7Order.timestampMillis(first) != 0L) {
      throw new VerificationFailure(
          "Expected exact timestamp 0 on initial epoch-zero call, got "
              + UuidV7Order.timestampMillis(first));
    }
    UUID prev = first;
    for (int i = 1; i < 5_000; i++) {
      UUID id = gen.next();
      StructureSuite.assertValidV7(id, "epoch-zero #" + i);
      if (UuidV7Order.compareUnsigned(id, prev) <= 0) {
        throw new VerificationFailure("Non-monotonic at epoch zero #" + i);
      }
      prev = id;
    }
  }

  private static void verifyPreEpochNegativeClock(UuidV7Factory factory) {
    AtomicLong clock = new AtomicLong(-1_000_000L);
    UuidV7Generator gen = factory.create(clock::get);
    UUID first = gen.next();
    StructureSuite.assertValidV7(first, "pre-epoch #0");
    if (UuidV7Order.timestampMillis(first) != 0L) {
      throw new VerificationFailure(
          "Expected negative pre-1970 clock to clamp to 0, got "
              + UuidV7Order.timestampMillis(first));
    }
    UUID prev = first;
    long[] negativeSteps = {-1_000_000L, -5_000_000L, Long.MIN_VALUE, -1L};
    for (long neg : negativeSteps) {
      clock.set(neg);
      for (int i = 0; i < 1_000; i++) {
        UUID id = gen.next();
        StructureSuite.assertValidV7(id, "pre-epoch t=" + neg + " #" + i);
        if (UuidV7Order.compareUnsigned(id, prev) <= 0) {
          throw new VerificationFailure(
              "Non-monotonic under pre-1970 negative clock t=" + neg + " at #" + i);
        }
        prev = id;
      }
    }
  }

  private static void verifyFrozenClock(UuidV7Factory factory) {
    long frozenTs = 1_767_225_600_000L; // 2026-01-01T00:00:00Z
    UuidV7Generator gen = factory.create(() -> frozenTs);
    UUID first = gen.next();
    StructureSuite.assertValidV7(first, "frozen #0");
    if (UuidV7Order.timestampMillis(first) != frozenTs) {
      throw new VerificationFailure(
          "Frozen clock initial timestamp mismatch: expected "
              + frozenTs
              + ", got "
              + UuidV7Order.timestampMillis(first));
    }
    UUID prev = first;
    for (int i = 1; i < 100_000; i++) {
      UUID id = gen.next();
      StructureSuite.assertValidV7(id, "frozen #" + i);
      long ts = UuidV7Order.timestampMillis(id);
      if (ts < frozenTs) {
        throw new VerificationFailure("Timestamp moved backward during frozen clock: " + ts);
      }
      if (UuidV7Order.compareUnsigned(id, prev) <= 0) {
        throw new VerificationFailure(
            "Non-monotonic under 100k frozen-clock calls at #" + i + ": " + prev + " -> " + id);
      }
      prev = id;
    }
  }

  private static void verifyBackwardClockJumps(UuidV7Factory factory) {
    long base = 1_780_000_000_000L;
    AtomicLong clock = new AtomicLong(base);
    UuidV7Generator gen = factory.create(clock::get);
    byte[] buf = new byte[48];

    long[] sequence = {
      base,
      base - 1,
      base - 500,
      base - 3_600_000L,
      0L,
      -10_000L,
      Long.MIN_VALUE,
      base - 10,
      base,
      base + 1,
      base - 100,
      base + 50
    };

    UUID prev = null;
    long maxObservedClock = base;
    for (long t : sequence) {
      clock.set(t);
      if (t > maxObservedClock) {
        maxObservedClock = t;
      }
      for (int i = 0; i < 1_000; i++) {
        UUID id;
        if ((i & 1) == 0) {
          id = gen.next();
        } else {
          Arrays.fill(buf, (byte) 'Q');
          gen.nextAscii(buf, 5);
          id = UuidV7Order.parseStrictLowercaseAscii(buf, 5);
        }
        StructureSuite.assertValidV7(id, "backward-jump t=" + t + " #" + i);
        long ts = UuidV7Order.timestampMillis(id);
        if (ts < maxObservedClock) {
          throw new VerificationFailure(
              "Timestamp regressed below high-water mark " + maxObservedClock + ": got " + ts);
        }
        if (prev != null && UuidV7Order.compareUnsigned(id, prev) <= 0) {
          throw new VerificationFailure(
              "Monotonicity violated on backward clock jump to "
                  + t
                  + ": "
                  + prev
                  + " -> "
                  + id);
        }
        prev = id;
      }
    }
  }

  /** Exercises crossing timestamp 0x7FFF_FFFF_FFFF -> 0x8000_0000_0000 (MSB bit 63 sign flip). */
  private static void verifyBit63SignedBoundaryCrossing(UuidV7Factory factory) {
    long beforeSignFlip = 0x7FFF_FFFF_FFFFL;
    long afterSignFlip = 0x8000_0000_0000L;
    AtomicLong clock = new AtomicLong(beforeSignFlip);
    UuidV7Generator gen = factory.create(clock::get);

    UUID a = gen.next();
    StructureSuite.assertValidV7(a, "sign-boundary before");
    if (UuidV7Order.timestampMillis(a) != beforeSignFlip) {
      throw new VerificationFailure("Expected timestamp 0x7FFFFFFFFFFF");
    }

    clock.set(afterSignFlip);
    UUID b = gen.next();
    StructureSuite.assertValidV7(b, "sign-boundary after");
    if (UuidV7Order.timestampMillis(b) != afterSignFlip) {
      throw new VerificationFailure("Expected timestamp 0x800000000000");
    }
    if (UuidV7Order.compareUnsigned(b, a) <= 0) {
      throw new VerificationFailure("Non-monotonic across MSB bit-63 sign flip!");
    }

    // Also test a regressed clock right after crossing bit 63
    clock.set(beforeSignFlip);
    UUID c = gen.next();
    StructureSuite.assertValidV7(c, "sign-boundary regressed");
    if (UuidV7Order.timestampMillis(c) < afterSignFlip) {
      throw new VerificationFailure("Timestamp regressed back across MSB bit-63 sign flip!");
    }
    if (UuidV7Order.compareUnsigned(c, b) <= 0) {
      throw new VerificationFailure("Non-monotonic on rollback across MSB bit-63 sign flip!");
    }
  }

  private static void verifyForwardLeapAndOscillation(UuidV7Factory factory) {
    long base = 1_780_000_000_000L;
    AtomicLong clock = new AtomicLong(base);
    UuidV7Generator gen = factory.create(clock::get);

    UUID prev = gen.next();
    long leap = base + 315_360_000_000L; // +10 years
    clock.set(leap);
    UUID afterLeap = gen.next();
    StructureSuite.assertValidV7(afterLeap, "forward-leap");
    if (UuidV7Order.timestampMillis(afterLeap) != leap) {
      throw new VerificationFailure(
          "Expected timestamp "
              + leap
              + " after forward leap, got "
              + UuidV7Order.timestampMillis(afterLeap));
    }
    if (UuidV7Order.compareUnsigned(afterLeap, prev) <= 0) {
      throw new VerificationFailure("Non-monotonic after forward leap");
    }
    prev = afterLeap;

    // Symmetric deterministic jitter in [-100, +99] using Math.floorMod
    long state = 0x9E37_79B9_7F4A_7C15L;
    long highWater = leap;
    for (int i = 0; i < 20_000; i++) {
      state ^= (state << 13);
      state ^= (state >>> 7);
      state ^= (state << 17);
      long delta = Math.floorMod(state, 200L) - 100L;
      long t = leap + delta;
      clock.set(t);
      if (t > highWater) {
        highWater = t;
      }
      UUID id = gen.next();
      StructureSuite.assertValidV7(id, "jitter #" + i);
      if (UuidV7Order.timestampMillis(id) < highWater) {
        throw new VerificationFailure("Timestamp fell below high-water mark during oscillation");
      }
      if (UuidV7Order.compareUnsigned(id, prev) <= 0) {
        throw new VerificationFailure("Non-monotonic under clock oscillation at #" + i);
      }
      prev = id;
    }
  }

  private static void verifyMaxTimestampAndRejectionRecovery(UuidV7Factory factory) {
    long maxTs = UuidV7Order.MAX_TIMESTAMP;
    AtomicLong clock = new AtomicLong(maxTs - 1);
    UuidV7Generator gen = factory.create(clock::get);

    UUID a = gen.next();
    StructureSuite.assertValidV7(a, "maxTs-1");
    if (UuidV7Order.timestampMillis(a) != maxTs - 1) {
      throw new VerificationFailure(
          "Expected timestamp MAX-1, got " + UuidV7Order.timestampMillis(a));
    }

    // Out-of-range clocks MUST throw IllegalStateException and leave generator recoverable!
    for (long badClock : new long[] {maxTs + 1, Long.MAX_VALUE}) {
      clock.set(badClock);
      try {
        UUID bad = gen.next();
        throw new VerificationFailure(
            "Expected IllegalStateException for clock=" + badClock + ", but returned " + bad);
      } catch (IllegalStateException expected) {
        // required
      }
    }

    // Recovery after rejected clock values
    clock.set(maxTs);
    UUID prev = a;
    for (int i = 0; i < 1_000; i++) {
      UUID id = gen.next();
      StructureSuite.assertValidV7(id, "maxTs #" + i);
      long ts = UuidV7Order.timestampMillis(id);
      if (ts != maxTs) {
        throw new VerificationFailure("Timestamp wrapped or corrupted at MAX_TIMESTAMP: " + ts);
      }
      if (UuidV7Order.compareUnsigned(id, prev) <= 0) {
        throw new VerificationFailure(
            "Non-monotonic at MAX_TIMESTAMP: " + prev + " -> " + id);
      }
      prev = id;
    }

    // Reject again at MAX_TIMESTAMP + 1 and confirm state is intact
    clock.set(maxTs + 1);
    try {
      UUID bad = gen.next();
      throw new VerificationFailure(
          "Expected IllegalStateException at MAX_TIMESTAMP + 1, got " + bad);
    } catch (IllegalStateException expected) {
      // required
    }

    clock.set(maxTs);
    UUID recovered = gen.next();
    StructureSuite.assertValidV7(recovered, "post-rejection recovery");
    if (UuidV7Order.compareUnsigned(recovered, prev) <= 0) {
      throw new VerificationFailure("Monotonicity lost after out-of-range clock rejection");
    }
  }
}
