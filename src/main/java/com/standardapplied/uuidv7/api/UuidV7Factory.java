/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.api;

import java.util.function.LongSupplier;

/**
 * Factory SPI for creating isolated {@link UuidV7Generator} instances.
 *
 * <p>Every submission must provide a public no-arg constructor implementing this interface. Both
 * the verification gauntlet and the benchmark harness call {@link #create(LongSupplier)} — passing
 * {@code System::currentTimeMillis} for live wall-clock runs and adversarial clock suppliers for
 * fault-injection suites — so verified and benchmarked code paths cannot diverge.
 */
public interface UuidV7Factory {

  /**
   * Creates a fresh, independent generator instance backed by the supplied epoch-millisecond clock.
   *
   * <p>Instances MUST NOT share mutable generation state across separate {@code create} calls and
   * MUST NOT spawn background threads.
   *
   * @param clockMillis supplier of Unix epoch milliseconds (e.g., {@code System::currentTimeMillis})
   * @return a fresh, independent {@link UuidV7Generator}
   */
  UuidV7Generator create(LongSupplier clockMillis);
}
