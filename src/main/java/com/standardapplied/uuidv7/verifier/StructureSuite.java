/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.SplittableRandom;
import java.util.UUID;
import java.util.concurrent.atomic.AtomicLong;
import java.util.regex.Pattern;

/**
 * Layer 1: RFC 9562 structural validity, canonical lowercase ASCII format, randomized buffer
 * offsets/poisoning, bounds checks, and shared state across {@code next()} and {@code nextAscii()}.
 */
public final class StructureSuite {

  private static final Pattern CANONICAL_V7 =
      Pattern.compile("^[0-9a-f]{8}-[0-9a-f]{4}-7[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$");

  private StructureSuite() {}

  public static void verify(UuidV7Factory factory) {
    verifyNext(factory.create(System::currentTimeMillis));
    verifyNextAsciiRandomized(factory.create(System::currentTimeMillis));
    verifyClockAccuracyOnBothApis(factory);
    verifyBoundsAndPreservation(factory.create(System::currentTimeMillis));
    verifyInterleaved(factory.create(System::currentTimeMillis));
  }

  private static void verifyNext(UuidV7Generator gen) {
    UUID prev = null;
    for (int i = 0; i < 100_000; i++) {
      UUID id = gen.next();
      if (id == null) {
        throw new VerificationFailure("next() returned null at iteration " + i);
      }
      assertValidV7(id, "next() #" + i);
      if (i < 2_000) {
        String s = id.toString();
        if (!CANONICAL_V7.matcher(s).matches()) {
          throw new VerificationFailure("Non-canonical UUIDv7 string: " + s);
        }
      }
      if (prev != null && UuidV7Order.compareUnsigned(id, prev) <= 0) {
        throw new VerificationFailure(
            "Single-thread next() not strictly monotonic at #" + i + ": " + prev + " -> " + id);
      }
      prev = id;
    }
  }

  /**
   * Randomizes destination buffer sizes, offsets (including 0, exact-end, and unaligned offsets),
   * randomized surrounding sentinel bytes, and poisons the 36-byte output region before EVERY call
   * so partial writes cannot survive by reusing stale bytes.
   */
  private static void verifyNextAsciiRandomized(UuidV7Generator gen) {
    SplittableRandom rng = new SplittableRandom(0x5A11_0001L);
    UUID prev = null;

    for (int i = 0; i < 50_000; i++) {
      int extra = (i % 7 == 0) ? 0 : rng.nextInt(1, 200);
      int len = UuidV7Generator.ASCII_LENGTH + extra;
      int offset;
      if (extra == 0) {
        offset = 0;
      } else if (i % 5 == 0) {
        offset = extra; // exact-end write
      } else {
        offset = rng.nextInt(0, extra + 1);
      }

      byte[] buf = new byte[len];
      byte[] snapshot = new byte[len];
      rng.nextBytes(buf);
      // Poison the output region with uppercase/invalid ASCII bytes to catch partial writes
      for (int k = 0; k < UuidV7Generator.ASCII_LENGTH; k++) {
        buf[offset + k] = (byte) ('G' + (k % 19));
      }
      System.arraycopy(buf, 0, snapshot, 0, len);

      gen.nextAscii(buf, offset);

      for (int p = 0; p < offset; p++) {
        if (buf[p] != snapshot[p]) {
          throw new VerificationFailure(
              "nextAscii() overwrote guard byte before offset at index " + p + " (offset=" + offset + ")");
        }
      }
      for (int p = offset + UuidV7Generator.ASCII_LENGTH; p < len; p++) {
        if (buf[p] != snapshot[p]) {
          throw new VerificationFailure(
              "nextAscii() overwrote guard byte after end at index " + p + " (offset=" + offset + ")");
        }
      }

      UUID parsed;
      try {
        parsed = UuidV7Order.parseStrictLowercaseAscii(buf, offset);
      } catch (IllegalArgumentException e) {
        String raw =
            new String(buf, offset, UuidV7Generator.ASCII_LENGTH, StandardCharsets.ISO_8859_1);
        throw new VerificationFailure(
            "Invalid ASCII UUIDv7 '" + raw + "' at offset=" + offset + ": " + e.getMessage());
      }
      assertValidV7(parsed, "nextAscii() #" + i);
      if (prev != null && UuidV7Order.compareUnsigned(parsed, prev) <= 0) {
        throw new VerificationFailure(
            "Single-thread nextAscii() not strictly monotonic at #"
                + i
                + ": "
                + prev
                + " -> "
                + parsed);
      }
      prev = parsed;
    }
  }

  private static void verifyClockAccuracyOnBothApis(UuidV7Factory factory) {
    AtomicLong clock = new AtomicLong(1_785_000_000_000L);
    UuidV7Generator gen = factory.create(clock::get);
    byte[] buf = new byte[40];

    for (int i = 0; i < 100; i++) {
      long expectedTs = 1_785_000_000_000L + i * 10L;
      clock.set(expectedTs);
      UUID id = gen.next();
      assertValidV7(id, "clock-check next() #" + i);
      if (UuidV7Order.timestampMillis(id) != expectedTs) {
        throw new VerificationFailure(
            "next() timestamp mismatch: expected "
                + expectedTs
                + ", got "
                + UuidV7Order.timestampMillis(id));
      }

      long expectedTs2 = expectedTs + 5L;
      clock.set(expectedTs2);
      Arrays.fill(buf, (byte) 'Z');
      gen.nextAscii(buf, 2);
      UUID parsed = UuidV7Order.parseStrictLowercaseAscii(buf, 2);
      assertValidV7(parsed, "clock-check nextAscii() #" + i);
      if (UuidV7Order.timestampMillis(parsed) != expectedTs2) {
        throw new VerificationFailure(
            "nextAscii() timestamp mismatch: expected "
                + expectedTs2
                + ", got "
                + UuidV7Order.timestampMillis(parsed));
      }
    }
  }

  private static void verifyBoundsAndPreservation(UuidV7Generator gen) {
    try {
      gen.nextAscii(null, 0);
      throw new VerificationFailure("nextAscii(null, 0) must throw NullPointerException");
    } catch (NullPointerException expected) {
      // expected
    }

    byte[] small = new byte[35];
    Arrays.fill(small, (byte) 0x3C);
    expectIobe(() -> gen.nextAscii(small, 0), "buffer length 35");
    assertAllEqual(small, (byte) 0x3C, "failed length-35 call mutated buffer");

    byte[] exact = new byte[36];
    Arrays.fill(exact, (byte) 0x4D);
    expectIobe(() -> gen.nextAscii(exact, -1), "negative offset -1");
    expectIobe(() -> gen.nextAscii(exact, Integer.MIN_VALUE), "Integer.MIN_VALUE offset");
    expectIobe(() -> gen.nextAscii(exact, 1), "offset + 36 > length");
    expectIobe(() -> gen.nextAscii(exact, 36), "offset == length");
    expectIobe(() -> gen.nextAscii(exact, Integer.MAX_VALUE), "Integer.MAX_VALUE offset");
    expectIobe(() -> gen.nextAscii(exact, Integer.MAX_VALUE - 10), "overflowing positive offset");
    assertAllEqual(exact, (byte) 0x4D, "failed invalid-offset call mutated buffer");
  }

  private static void verifyInterleaved(UuidV7Generator gen) {
    SplittableRandom rng = new SplittableRandom(0x5A11_0002L);
    byte[] buf = new byte[64];
    UUID prev = null;
    for (int i = 0; i < 50_000; i++) {
      UUID curr;
      if (rng.nextBoolean()) {
        curr = gen.next();
      } else {
        int off = rng.nextInt(0, buf.length - UuidV7Generator.ASCII_LENGTH + 1);
        Arrays.fill(buf, (byte) 'X');
        gen.nextAscii(buf, off);
        curr = UuidV7Order.parseStrictLowercaseAscii(buf, off);
      }
      assertValidV7(curr, "interleaved #" + i);
      if (prev != null && UuidV7Order.compareUnsigned(curr, prev) <= 0) {
        throw new VerificationFailure(
            "Interleaved next()/nextAscii() broke monotonicity at #"
                + i
                + ": "
                + prev
                + " -> "
                + curr);
      }
      prev = curr;
    }
  }

  static void assertValidV7(UUID id, String context) {
    int version = UuidV7Order.version(id);
    if (version != 7) {
      throw new VerificationFailure("Expected version 7, got " + version + " at " + context);
    }
    int variant = UuidV7Order.variantBits(id);
    if (variant != 2) {
      throw new VerificationFailure(
          "Expected RFC 9562 variant bits 0b10 (2), got " + variant + " at " + context);
    }
  }

  private static void expectIobe(Runnable action, String desc) {
    try {
      action.run();
    } catch (IndexOutOfBoundsException expected) {
      return;
    }
    throw new VerificationFailure(
        "nextAscii() failed to throw IndexOutOfBoundsException for " + desc);
  }

  private static void assertAllEqual(byte[] buf, byte expected, String msg) {
    for (byte b : buf) {
      if (b != expected) {
        throw new VerificationFailure(msg);
      }
    }
  }
}
