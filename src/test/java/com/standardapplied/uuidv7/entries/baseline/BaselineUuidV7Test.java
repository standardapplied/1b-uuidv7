/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.entries.baseline;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import com.standardapplied.uuidv7.verifier.BytecodeAuditor;
import com.standardapplied.uuidv7.verifier.ClockChaosSuite;
import com.standardapplied.uuidv7.verifier.ConcurrencySuite;
import com.standardapplied.uuidv7.verifier.DriftSuite;
import com.standardapplied.uuidv7.verifier.EntryLoader;
import com.standardapplied.uuidv7.verifier.RandomnessSuite;
import com.standardapplied.uuidv7.verifier.StructureSuite;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.UUID;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import org.junit.jupiter.api.Test;

class BaselineUuidV7Test {

  private final BaselineUuidV7Factory factory = new BaselineUuidV7Factory();

  @Test
  void deterministicBitLayoutGoldenVector() {
    long ts = 0x0195_ABCD_1234L;
    int rawSeed = 0xFFFF_CAFE; // masked to 23-bit guard-bit-0 seed -> 0x7F_CAFE
    int expectedCnt = rawSeed & 0x007F_FFFF; // cntHi = 0x7FC, cntLo = 0xAFE
    long rawRand = 0xFEDC_BA98_7654_3210L;
    long expectedRand50 = rawRand & 0x0003_FFFF_FFFF_FFFFL;

    UuidV7Generator gen =
        BaselineUuidV7Factory.createDeterministic(() -> ts, () -> rawSeed, () -> rawRand);

    UUID id = gen.next();
    assertEquals(ts, UuidV7Order.timestampMillis(id));
    assertEquals(7, UuidV7Order.version(id));
    assertEquals(2, UuidV7Order.variantBits(id));
    assertEquals(expectedCnt >>> 12, UuidV7Order.randA(id));
    assertEquals(
        (((long) (expectedCnt & 0xFFF)) << 50) | expectedRand50, UuidV7Order.randB(id));

    long expectedMsb = (ts << 16) | 0x7000L | (expectedCnt >>> 12);
    long expectedLsb = 0x8000_0000_0000_0000L | (((long) (expectedCnt & 0xFFF)) << 50) | expectedRand50;
    assertEquals(expectedMsb, id.getMostSignificantBits());
    assertEquals(expectedLsb, id.getLeastSignificantBits());
  }

  @Test
  void deterministicCounterCarryRolloverAndTerminalExhaustion() {
    // Start seed at 0x007F_FFFF, verify carry across low-12-bit boundary, rollover at 0x00FF_FFFF,
    // and terminal exhaustion + repeated exhaustion at MAX_TIMESTAMP.
    long ts = UuidV7Order.MAX_TIMESTAMP - 1;
    AtomicLong clock = new AtomicLong(ts);
    int[] seeds = {0x0000_0FFE, 0x007F_FFFF};
    int[] seedIdx = {0};

    UuidV7Generator gen =
        BaselineUuidV7Factory.createDeterministic(
            clock::get, () -> seeds[Math.min(seedIdx[0]++, seeds.length - 1)], () -> 0x12345L);

    // 1. Low-12-bit carry: 0x000FFE -> 0x000FFF -> 0x001000
    UUID u0 = gen.next();
    UUID u1 = gen.next();
    UUID u2 = gen.next();
    assertEquals(0x000, UuidV7Order.randA(u0));
    assertEquals(0x000, UuidV7Order.randA(u1));
    assertEquals(0x001, UuidV7Order.randA(u2));
    assertTrue(UuidV7Order.compareUnsigned(u0, u1) < 0);
    assertTrue(UuidV7Order.compareUnsigned(u1, u2) < 0);

    // 2. Advance to MAX_TIMESTAMP - 1 rollover all the way into MAX_TIMESTAMP, then exhaust!
    // Use a fresh generator starting at seed 0x7F_FFFF (max guard-0 seed = 8,388,609 IDs to rollover)
    // Even faster: verify exact rollover from MAX_TIMESTAMP - 1 -> MAX_TIMESTAMP -> exhaustion
    UuidV7Generator exhaustGen =
        BaselineUuidV7Factory.createDeterministic(
            () -> UuidV7Order.MAX_TIMESTAMP - 1, () -> 0x007F_FFFF, () -> 0L);

    // 8,388,609 IDs fill [0x7FFFFF .. 0xFFFFFF] at MAX_TIMESTAMP - 1
    UUID prev = null;
    for (int i = 0; i < 8_388_609; i++) {
      prev = exhaustGen.next();
    }
    assertEquals(UuidV7Order.MAX_TIMESTAMP - 1, UuidV7Order.timestampMillis(prev));
    assertEquals(0xFFF, UuidV7Order.randA(prev));

    // Next call MUST roll over logically to MAX_TIMESTAMP with seed 0x7FFFFF
    UUID rolled = exhaustGen.next();
    assertEquals(UuidV7Order.MAX_TIMESTAMP, UuidV7Order.timestampMillis(rolled));
    assertTrue(UuidV7Order.compareUnsigned(prev, rolled) < 0);

    // Finish remaining 8,388,608 IDs at MAX_TIMESTAMP
    UUID lastValid = rolled;
    for (int i = 1; i < 8_388_609; i++) {
      lastValid = exhaustGen.next();
    }
    assertEquals(UuidV7Order.MAX_TIMESTAMP, UuidV7Order.timestampMillis(lastValid));
    assertEquals(0xFFF, UuidV7Order.randA(lastValid));

    // Terminal exhaustion: MUST throw and stay exhausted on repeated calls!
    assertThrows(IllegalStateException.class, exhaustGen::next);
    assertThrows(IllegalStateException.class, exhaustGen::next);
  }

  @Test
  void randomProviderFailuresAreFullyExceptionAtomic() {
    AtomicLong clock = new AtomicLong(1_000L);
    AtomicBoolean failSeed = new AtomicBoolean(false);
    AtomicBoolean failRand50 = new AtomicBoolean(false);

    UuidV7Generator gen =
        BaselineUuidV7Factory.createDeterministic(
            clock::get,
            () -> {
              if (failSeed.get()) {
                throw new RuntimeException("simulated seed failure");
              }
              return 0x0001_0000;
            },
            () -> {
              if (failRand50.get()) {
                throw new RuntimeException("simulated rand50 failure");
              }
              return 0xABCDL;
            });

    UUID first = gen.next();
    assertEquals(1_000L, UuidV7Order.timestampMillis(first));

    // 1. Trailing rand50 failure at ts=2000 must NOT advance state to 2000
    clock.set(2_000L);
    failRand50.set(true);
    assertThrows(RuntimeException.class, gen::next);

    failRand50.set(false);
    clock.set(1_001L);
    UUID afterRand50Recovery = gen.next();
    assertEquals(1_001L, UuidV7Order.timestampMillis(afterRand50Recovery));

    // 2. Seed failure at ts=3000 must NOT mutate state prematurely
    clock.set(3_000L);
    failSeed.set(true);
    assertThrows(RuntimeException.class, gen::next);

    failSeed.set(false);
    UUID afterSeedRecovery = gen.next();
    assertEquals(3_000L, UuidV7Order.timestampMillis(afterSeedRecovery));
    assertEquals(0x010, UuidV7Order.randA(afterSeedRecovery));
    assertTrue(UuidV7Order.compareUnsigned(afterRand50Recovery, afterSeedRecovery) < 0);
  }

  @Test
  void invalidNextAsciiDoesNotConsumeSequenceSlot() {
    UuidV7Generator gen =
        BaselineUuidV7Factory.createDeterministic(() -> 1_000L, () -> 0x0000_0005, () -> 0L);

    UUID first = gen.next();
    assertEquals(0x000, UuidV7Order.randA(first));
    assertEquals(5L, UuidV7Order.randB(first) >>> 50);

    byte[] buf = new byte[36];
    assertThrows(IndexOutOfBoundsException.class, () -> gen.nextAscii(buf, -1));
    assertThrows(NullPointerException.class, () -> gen.nextAscii(null, 0));

    // Next valid call MUST receive counter 6 (not 7 or 8!)
    UUID second = gen.next();
    assertEquals(6L, UuidV7Order.randB(second) >>> 50);
  }

  @Test
  void unsignedComparisonMatchesCanonicalStringOrderAboveBit63() {
    UUID a = new UUID(0x7FFF_FFFF_FFFF_7000L, 0x8000_0000_0000_0001L);
    UUID b = new UUID(0x8000_0000_0000_7000L, 0x8000_0000_0000_0001L);

    assertTrue(a.compareTo(b) > 0, "Sanity check: JDK UUID.compareTo is signed");
    assertTrue(UuidV7Order.compareUnsigned(a, b) < 0);
    assertTrue(a.toString().compareTo(b.toString()) < 0);
  }

  @Test
  void strictAsciiParserRejectsUppercaseBadHyphensAndOverflowingOffsets() {
    // Fixed vector guaranteed to contain hex letters a-f
    String canonical = "0195abcd-1234-7ef0-89ab-cdef01234567";
    byte[] lower = canonical.getBytes(StandardCharsets.US_ASCII);
    byte[] upper = canonical.toUpperCase().getBytes(StandardCharsets.US_ASCII);

    UUID parsed = UuidV7Order.parseStrictLowercaseAscii(lower, 0);
    assertEquals(canonical, parsed.toString());

    assertThrows(
        IllegalArgumentException.class, () -> UuidV7Order.parseStrictLowercaseAscii(upper, 0));
    assertThrows(
        IllegalArgumentException.class,
        () -> UuidV7Order.parseStrictLowercaseAscii(lower, Integer.MAX_VALUE));
    assertThrows(
        IllegalArgumentException.class,
        () -> UuidV7Order.parseStrictLowercaseAscii(lower, Integer.MAX_VALUE - 5));
    assertThrows(
        IllegalArgumentException.class, () -> UuidV7Order.parseStrictLowercaseAscii(null, 0));

    lower[8] = '_';
    assertThrows(
        IllegalArgumentException.class, () -> UuidV7Order.parseStrictLowercaseAscii(lower, 0));
  }

  @Test
  void baselinePassesManifestBytecodeAuditAndAllFiveRuntimeLayers() throws Exception {
    Path repoRoot = Path.of("").toAbsolutePath();
    EntryLoader.EntryMetadata meta = EntryLoader.loadMetadata(repoRoot, "baseline");
    BytecodeAuditor.AuditResult audit =
        BytecodeAuditor.auditEntry(repoRoot.resolve("target/classes"), "baseline", meta.factoryClass());
    assertTrue(audit.classCount() >= 2);

    StructureSuite.verify(factory);
    ClockChaosSuite.verify(factory);
    ConcurrencySuite.verify(factory);
    DriftSuite.DriftReport drift = DriftSuite.verify(factory);
    assertTrue(drift.maxAheadMs() <= DriftSuite.MAX_AHEAD_MS);
    assertTrue(drift.minDeltaMs() >= -DriftSuite.MAX_BEHIND_MS);
    RandomnessSuite.RandomnessReport rand = RandomnessSuite.verify(factory);
    assertTrue(rand.counterInitEntropyBits() >= 7.0);
  }
}
