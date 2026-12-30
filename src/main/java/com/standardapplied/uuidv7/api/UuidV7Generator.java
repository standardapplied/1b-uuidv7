/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.api;

import java.nio.charset.StandardCharsets;
import java.util.Objects;
import java.util.UUID;

/**
 * Contract for an RFC 9562 UUIDv7 generator competing in the 1B-UUIDv7 challenge.
 *
 * <p>Every implementation MUST satisfy all challenge invariants simultaneously on a single shared
 * instance accessed concurrently by multiple threads:
 *
 * <ol>
 *   <li><strong>RFC 9562 §5.7 structural validity:</strong> 48-bit unsigned Unix epoch
 *       milliseconds, 4-bit version {@code 0111} (7), 2-bit variant {@code 10}.
 *   <li><strong>Canonical lowercase ASCII formatting (challenge rule):</strong> {@link
 *       #nextAscii(byte[], int)} writes exact lowercase {@code
 *       xxxxxxxx-xxxx-7xxx-yxxx-xxxxxxxxxxxx} into the caller-provided buffer without disturbing
 *       bytes outside {@code [offset, offset + 36)}.
 *   <li><strong>Global real-time linearizability (challenge rule):</strong> if successful
 *       invocation {@code A} ({@link #next()} or {@link #nextAscii(byte[], int)}) returns before
 *       successful invocation {@code B} starts on any thread, then {@code unsigned128(A) <
 *       unsigned128(B)}.
 *   <li><strong>Strict uniqueness:</strong> no two successful invocations on an instance ever
 *       return the same 128-bit UUID, even under concurrency, frozen clocks, or backward clock
 *       steps.
 *   <li><strong>Bounded wall-clock drift (challenge rule):</strong> under a monotonic production
 *       wall clock, embedded {@code unix_ts_ms} for a call bracketed by {@code [wallBefore,
 *       wallAfter]} remains within {@code [wallBefore - 1 ms, wallAfter + 50 ms]}.
 *   <li><strong>Cryptographic randomness (RFC 9562 §6.9 SHOULD, mandatory challenge rule):</strong>
 *       at least 32 bits of fresh, independent CSPRNG output per UUID plus randomized counter
 *       initialization on fresh millisecond ticks.
 * </ol>
 */
public interface UuidV7Generator {

  /** Canonical RFC 9562 hyphenated UUID string length in ASCII bytes. */
  int ASCII_LENGTH = 36;

  /**
   * Generates the next UUIDv7 as a {@link UUID}.
   *
   * @return a new RFC 9562 UUIDv7
   * @throws IllegalStateException if the clock exceeds 48-bit range or the 48-bit timestamp space
   *     is exhausted
   */
  UUID next();

  /**
   * Generates the next UUIDv7 and writes its canonical 36-byte lowercase ASCII representation
   * ({@code xxxxxxxx-xxxx-7xxx-yxxx-xxxxxxxxxxxx}) into {@code dst} starting at {@code offset}.
   *
   * <p>Calls to {@link #next()} and {@link #nextAscii(byte[], int)} on the same generator instance
   * MUST share the same linearizable monotonic state. Invalid buffer bounds MUST throw before
   * mutating {@code dst} or consuming a sequence slot.
   *
   * @param dst destination buffer with at least {@code offset + 36} bytes
   * @param offset starting index in {@code dst}
   * @throws NullPointerException if {@code dst} is null
   * @throws IndexOutOfBoundsException if {@code offset < 0} or {@code offset > dst.length - 36}
   * @throws IllegalStateException if the clock exceeds 48-bit range or the 48-bit timestamp space
   *     is exhausted
   */
  default void nextAscii(byte[] dst, int offset) {
    Objects.requireNonNull(dst, "dst");
    Objects.checkFromIndexSize(offset, ASCII_LENGTH, dst.length);
    byte[] ascii = next().toString().getBytes(StandardCharsets.US_ASCII);
    System.arraycopy(ascii, 0, dst, offset, ASCII_LENGTH);
  }
}
