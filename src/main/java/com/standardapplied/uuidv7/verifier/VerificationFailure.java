/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import java.io.Serial;

/** Thrown when a submission fails any layer of the verification gauntlet. */
public final class VerificationFailure extends RuntimeException {
  @Serial private static final long serialVersionUID = 1L;

  public VerificationFailure(String message) {
    super(message);
  }
}
