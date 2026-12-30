/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.api;

import java.util.Arrays;
import java.util.UUID;

/**
 * Canonical unsigned 128-bit ordering and RFC 9562 field utilities for UUIDv7.
 *
 * <p><strong>Important JDK pitfall:</strong> {@link UUID#compareTo(UUID)} uses signed {@code long}
 * comparisons and does NOT match RFC 9562 unsigned 128-bit / canonical lexicographical order when
 * the most significant bit of {@code mostSignificantBits} is set (years 6429–10889). Always use
 * {@link #compareUnsigned(UUID, UUID)} for canonical ordering.
 */
public final class UuidV7Order {

  /** Maximum representable 48-bit unsigned Unix epoch millisecond timestamp (year 10889). */
  public static final long MAX_TIMESTAMP = 0xFFFF_FFFF_FFFFL;

  private static final int[] HEX_VAL = new int[128];

  static {
    Arrays.fill(HEX_VAL, -1);
    for (int i = '0'; i <= '9'; i++) {
      HEX_VAL[i] = i - '0';
    }
    for (int i = 'a'; i <= 'f'; i++) {
      HEX_VAL[i] = 10 + (i - 'a');
    }
  }

  private UuidV7Order() {}

  /**
   * Compares two UUIDs in canonical unsigned 128-bit big-endian order (identical to RFC 9562
   * lowercase string lexicographical order).
   */
  public static int compareUnsigned(UUID a, UUID b) {
    int cmp = Long.compareUnsigned(a.getMostSignificantBits(), b.getMostSignificantBits());
    if (cmp != 0) {
      return cmp;
    }
    return Long.compareUnsigned(a.getLeastSignificantBits(), b.getLeastSignificantBits());
  }

  /**
   * Compares two raw {@code (msb, lsb)} pairs in canonical unsigned 128-bit big-endian order.
   */
  public static int compareUnsigned(long msbA, long lsbA, long msbB, long lsbB) {
    int cmp = Long.compareUnsigned(msbA, msbB);
    if (cmp != 0) {
      return cmp;
    }
    return Long.compareUnsigned(lsbA, lsbB);
  }

  /** Extracts the 48-bit unsigned Unix millisecond timestamp from a UUIDv7. */
  public static long timestampMillis(UUID uuid) {
    return uuid.getMostSignificantBits() >>> 16;
  }

  /** Extracts the 4-bit version field (must be 7 for UUIDv7). */
  public static int version(UUID uuid) {
    return (int) ((uuid.getMostSignificantBits() >>> 12) & 0xFL);
  }

  /** Extracts the top 2 variant bits (must be 0b10 == 2 for RFC 9562). */
  public static int variantBits(UUID uuid) {
    return (int) (uuid.getLeastSignificantBits() >>> 62);
  }

  /** Extracts the 12-bit {@code rand_a} field. */
  public static int randA(UUID uuid) {
    return (int) (uuid.getMostSignificantBits() & 0xFFFL);
  }

  /** Extracts the 62-bit {@code rand_b} field. */
  public static long randB(UUID uuid) {
    return uuid.getLeastSignificantBits() & 0x3FFF_FFFF_FFFF_FFFFL;
  }

  /**
   * Strictly parses a canonical lowercase 36-byte ASCII UUID ({@code
   * xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx}) into a {@link UUID}.
   *
   * <p>Performs syntactic validation only (rejects uppercase hex digits, wrong hyphen positions,
   * and non-ASCII characters). Callers must separately check {@link #version(UUID)} and {@link
   * #variantBits(UUID)} for semantic UUIDv7 conformance.
   *
   * @throws IllegalArgumentException if {@code buf} is null, bounds are invalid, or the 36 bytes
   *     are not strictly canonical lowercase hex with RFC 9562 hyphens
   */
  public static UUID parseStrictLowercaseAscii(byte[] buf, int offset) {
    if (buf == null || offset < 0 || offset > buf.length - UuidV7Generator.ASCII_LENGTH) {
      throw new IllegalArgumentException("Buffer too small for 36-byte UUID at offset " + offset);
    }
    if (buf[offset + 8] != '-'
        || buf[offset + 13] != '-'
        || buf[offset + 18] != '-'
        || buf[offset + 23] != '-') {
      throw new IllegalArgumentException("Missing canonical hyphens in UUID ASCII output");
    }

    long msb =
        (parseHex(buf, offset, 8) << 32)
            | (parseHex(buf, offset + 9, 4) << 16)
            | parseHex(buf, offset + 14, 4);
    long lsb = (parseHex(buf, offset + 19, 4) << 48) | parseHex(buf, offset + 24, 12);
    return new UUID(msb, lsb);
  }

  private static long parseHex(byte[] buf, int offset, int digits) {
    long value = 0;
    for (int i = 0; i < digits; i++) {
      int b = buf[offset + i] & 0xFF;
      int v = (b < 128) ? HEX_VAL[b] : -1;
      if (v < 0) {
        throw new IllegalArgumentException(
            "Invalid lowercase hex byte 0x"
                + Integer.toHexString(b)
                + " at UUID position "
                + (offset + i));
      }
      value = (value << 4) | v;
    }
    return value;
  }
}
