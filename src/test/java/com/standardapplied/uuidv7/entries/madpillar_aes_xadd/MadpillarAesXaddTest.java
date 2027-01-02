/*
 * Copyright (c) 2026 madpillar
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.entries.madpillar_aes_xadd;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import com.standardapplied.uuidv7.entries.madpillar_aes_xadd.MadpillarAesXaddFactory.MadpillarAesXaddGenerator;
import com.standardapplied.uuidv7.entries.madpillar_aes_xadd.MadpillarAesXaddFactory.MadpillarAesXaddGenerator.AesCtrCsprng;
import com.standardapplied.uuidv7.verifier.BytecodeAuditor;
import com.standardapplied.uuidv7.verifier.ClockChaosSuite;
import com.standardapplied.uuidv7.verifier.ConcurrencySuite;
import com.standardapplied.uuidv7.verifier.DriftSuite;
import com.standardapplied.uuidv7.verifier.EntryLoader;
import com.standardapplied.uuidv7.verifier.RandomnessSuite;
import com.standardapplied.uuidv7.verifier.StructureSuite;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.Set;
import java.util.UUID;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;
import java.util.function.LongSupplier;
import javax.crypto.Cipher;
import javax.crypto.spec.IvParameterSpec;
import javax.crypto.spec.SecretKeySpec;
import org.junit.jupiter.api.Test;

class MadpillarAesXaddTest {

  private final MadpillarAesXaddFactory factory = new MadpillarAesXaddFactory();

  @Test
  void swarFormatterMatchesGoldenVectorsAtAllOffsets() {
    long[][] vectors = {
      {0x0000_0000_0000_7000L, 0x8000_0000_0000_0000L},
      {0x0195_ABCD_1234_7EF0L, 0x9ABC_DEF0_1234_5678L},
      {0x7FFF_FFFF_FFFF_7FFFL, 0xBFFF_FFFF_FFFF_FFFFL},
      {0x8000_0000_0000_7001L, 0xA5A5_5A5A_F0F0_0F0FL},
      {0xFFFF_FFFF_FFFF_7FFFL, 0xB123_4567_89AB_CDEFL}
    };

    for (long[] vec : vectors) {
      UUID expected = new UUID(vec[0], vec[1]);
      String expectedStr = expected.toString();
      for (int offset = 0; offset <= 15; offset++) {
        byte[] buf = new byte[offset + UuidV7Generator.ASCII_LENGTH + 7];
        Arrays.fill(buf, (byte) 'Z');
        MadpillarAesXaddGenerator.formatAscii(vec[0], vec[1], buf, offset);
        String actual =
            new String(buf, offset, UuidV7Generator.ASCII_LENGTH, StandardCharsets.US_ASCII);
        assertEquals(expectedStr, actual, "Mismatch at offset=" + offset);
        for (int i = 0; i < offset; i++) {
          assertEquals((byte) 'Z', buf[i]);
        }
        for (int i = offset + UuidV7Generator.ASCII_LENGTH; i < buf.length; i++) {
          assertEquals((byte) 'Z', buf[i]);
        }
      }
    }
  }

  @Test
  void productionNextAsciiMatchesUuidToStringAtAllOffsetsAndBoundaries() {
    long[] timestamps = {
      0L,
      1_780_000_000_000L,
      1_780_000_000_000L + MadpillarAesXaddGenerator.MAX_DELTA,
      1_780_000_000_000L + MadpillarAesXaddGenerator.MAX_DELTA + 1L,
      0x7FFF_FFFF_FFFFL,
      0x8000_0000_0000L,
      UuidV7Order.MAX_TIMESTAMP
    };
    AtomicLong clock = new AtomicLong(0L);
    MadpillarAesXaddGenerator gen = (MadpillarAesXaddGenerator) factory.create(clock::get);

    UUID prev = null;
    for (long ts : timestamps) {
      clock.set(ts);
      for (int offset = 0; offset <= 15; offset++) {
        byte[] buf = new byte[offset + UuidV7Generator.ASCII_LENGTH + 9];
        Arrays.fill(buf, (byte) 'M');
        gen.nextAscii(buf, offset);
        for (int i = 0; i < offset; i++) {
          assertEquals((byte) 'M', buf[i], "Corrupted leading guard byte");
        }
        for (int i = offset + UuidV7Generator.ASCII_LENGTH; i < buf.length; i++) {
          assertEquals((byte) 'M', buf[i], "Corrupted trailing guard byte");
        }
        UUID parsed = UuidV7Order.parseStrictLowercaseAscii(buf, offset);
        String actualStr =
            new String(buf, offset, UuidV7Generator.ASCII_LENGTH, StandardCharsets.US_ASCII);
        assertEquals(parsed.toString(), actualStr);
        assertEquals(7, UuidV7Order.version(parsed));
        assertEquals(2, UuidV7Order.variantBits(parsed));
        assertEquals(ts, UuidV7Order.timestampMillis(parsed));
        if (prev != null) {
          assertTrue(UuidV7Order.compareUnsigned(prev, parsed) < 0);
        }
        prev = parsed;
      }
    }
  }

  @Test
  void asciiPrefixCacheHandlesLsbHi16MsbAndMaxDeltaBoundaries() {
    long baseTs = 1_780_000_000_000L;
    AtomicLong clock = new AtomicLong(baseTs);
    MadpillarAesXaddGenerator gen = (MadpillarAesXaddGenerator) factory.create(clock::get);

    byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH + 8];
    // Position counter just below a 16-bit prefixKey rollover (0x0000_FFFD)
    gen.forceStateForTest(baseTs, 0x0000_FFFCL);
    UUID prev = null;
    for (int i = 0; i < 16; i++) {
      Arrays.fill(buf, (byte) 'Q');
      gen.nextAscii(buf, 3);
      UUID id = UuidV7Order.parseStrictLowercaseAscii(buf, 3);
      assertEquals(7, UuidV7Order.version(id));
      assertEquals(2, UuidV7Order.variantBits(id));
      assertEquals(baseTs, UuidV7Order.timestampMillis(id));
      assertEquals(0x0000_FFFDL + i, extractCounter42(id));
      if (prev != null) {
        assertTrue(UuidV7Order.compareUnsigned(prev, id) < 0);
      }
      prev = id;
    }

    // Position counter just below a 30-bit MSB counter rollover (0x3FFF_FFFD)
    gen.forceStateForTest(baseTs, 0x3FFF_FFFCL);
    for (int i = 0; i < 16; i++) {
      Arrays.fill(buf, (byte) 'W');
      gen.nextAscii(buf, 5);
      UUID id = UuidV7Order.parseStrictLowercaseAscii(buf, 5);
      assertEquals(baseTs, UuidV7Order.timestampMillis(id));
      assertEquals(0x3FFF_FFFDL + i, extractCounter42(id));
      assertTrue(UuidV7Order.compareUnsigned(prev, id) < 0);
      prev = id;
    }

    // Exact MAX_DELTA (in-place CAS within same epoch) followed by MAX_DELTA + 1 (epoch rotation)
    long atMaxDelta = baseTs + MadpillarAesXaddGenerator.MAX_DELTA;
    clock.set(atMaxDelta);
    gen.nextAscii(buf, 1);
    UUID idMaxDelta = UuidV7Order.parseStrictLowercaseAscii(buf, 1);
    assertEquals(atMaxDelta, UuidV7Order.timestampMillis(idMaxDelta));
    assertTrue(UuidV7Order.compareUnsigned(prev, idMaxDelta) < 0);
    prev = idMaxDelta;

    long pastMaxDelta = atMaxDelta + 1L;
    clock.set(pastMaxDelta);
    gen.nextAscii(buf, 1);
    UUID idPastMaxDelta = UuidV7Order.parseStrictLowercaseAscii(buf, 1);
    assertEquals(pastMaxDelta, UuidV7Order.timestampMillis(idPastMaxDelta));
    assertTrue(UuidV7Order.compareUnsigned(prev, idPastMaxDelta) < 0);
    prev = idPastMaxDelta;

    // Force same packed prefix across a rotated epoch to verify Epoch identity invalidation
    gen.forceStateForTest(pastMaxDelta + 5_000_000L, 0x0000_0010L);
    clock.set(pastMaxDelta + 5_000_000L);
    gen.nextAscii(buf, 2);
    UUID idNewEp = UuidV7Order.parseStrictLowercaseAscii(buf, 2);
    assertEquals(pastMaxDelta + 5_000_000L, UuidV7Order.timestampMillis(idNewEp));
    assertEquals(0x0000_0011L, extractCounter42(idNewEp));
    assertTrue(UuidV7Order.compareUnsigned(prev, idNewEp) < 0);
  }

  @Test
  void coldThreadInvalidClockRejectsBeforeConsumingSlotAndRecovers() throws Exception {
    AtomicLong clock = new AtomicLong(UuidV7Order.MAX_TIMESTAMP + 1L);
    UuidV7Generator gen = factory.create(clock::get);

    try (ExecutorService pool = Executors.newSingleThreadExecutor()) {
      Future<?> f =
          pool.submit(
              () -> {
                IllegalStateException ex1 = assertThrows(IllegalStateException.class, gen::next);
                assertTrue(ex1.getMessage().contains("48-bit"));
                byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH];
                Arrays.fill(buf, (byte) 'K');
                IllegalStateException ex2 =
                    assertThrows(IllegalStateException.class, () -> gen.nextAscii(buf, 0));
                assertTrue(ex2.getMessage().contains("48-bit"));
                for (byte b : buf) {
                  assertEquals((byte) 'K', b);
                }

                clock.set(1_780_000_000_000L);
                UUID id = gen.next();
                assertEquals(1_780_000_000_000L, UuidV7Order.timestampMillis(id));
              });
      f.get(15, TimeUnit.SECONDS);
    }
  }

  @Test
  void aesCtrCsprngMatchesIndependentJceReferenceAcrossRekeyAndMixedReads() throws Exception {
    byte[] key = new byte[32];
    byte[] iv = new byte[16];
    for (int i = 0; i < 32; i++) {
      key[i] = (byte) (i * 7 + 3);
    }
    for (int i = 0; i < 16; i++) {
      iv[i] = (byte) (i * 13 + 5);
    }

    AesCtrCsprng sut = new AesCtrCsprng(key, iv);

    Cipher ref = Cipher.getInstance("AES/CTR/NoPadding");
    ref.init(Cipher.ENCRYPT_MODE, new SecretKeySpec(key, "AES"), new IvParameterSpec(iv));
    byte[] zeros = new byte[AesCtrCsprng.BUF_SIZE];
    byte[] refBuf = new byte[AesCtrCsprng.BUF_SIZE];

    // Check first 511 buffers (511 * 8 KiB) including interleaved nextInt()/nextLong() on buffer 0
    // and testing a 4-byte-remaining nextLong() rollover on buffer 1!
    for (int b = 0; b < AesCtrCsprng.REFILLS_PER_REKEY - 1; b++) {
      ref.update(zeros, 0, zeros.length, refBuf, 0);
      ByteBuffer bb = ByteBuffer.wrap(refBuf).order(ByteOrder.LITTLE_ENDIAN);
      if (b == 0) {
        // Interleave int and long reads cleanly
        for (int j = 0; j < AesCtrCsprng.BUF_SIZE / 16; j++) {
          assertEquals(bb.getInt(), sut.nextInt());
          assertEquals(bb.getLong(), sut.nextLong());
          assertEquals(bb.getInt(), sut.nextInt());
        }
      } else {
        for (int j = 0; j < AesCtrCsprng.BUF_SIZE / 4; j++) {
          int expected = bb.getInt();
          int actual = sut.nextInt();
          if (b == 1 || b == AesCtrCsprng.REFILLS_PER_REKEY - 2 || j == 0) {
            assertEquals(expected, actual, "Mismatch at buffer " + b + " word " + j);
          }
        }
      }
    }

    // Refill 512: first 48 bytes become the new key (32B) + IV (16B) and are skipped
    ref.update(zeros, 0, zeros.length, refBuf, 0);
    byte[] nextKey = Arrays.copyOfRange(refBuf, 0, 32);
    byte[] nextIv = Arrays.copyOfRange(refBuf, 32, 48);
    ByteBuffer postRekeyBb = ByteBuffer.wrap(refBuf).order(ByteOrder.LITTLE_ENDIAN);
    postRekeyBb.position(48);
    // Leave 4 bytes at end of rekey buffer, then call nextLong() to verify boundary refill!
    int intsToLeaveFourBytes = (AesCtrCsprng.BUF_SIZE - 48) / 4 - 1;
    for (int j = 0; j < intsToLeaveFourBytes; j++) {
      assertEquals(postRekeyBb.getInt(), sut.nextInt(), "Mismatch in rekey buffer word " + j);
    }

    // Next nextLong() cannot fit in remaining 4 bytes -> triggers refill from rekeyed cipher!
    ref.init(Cipher.ENCRYPT_MODE, new SecretKeySpec(nextKey, "AES"), new IvParameterSpec(nextIv));
    ref.update(zeros, 0, zeros.length, refBuf, 0);
    ByteBuffer nextEpochBb = ByteBuffer.wrap(refBuf).order(ByteOrder.LITTLE_ENDIAN);
    for (int j = 0; j < 64; j++) {
      assertEquals(nextEpochBb.getLong(), sut.nextLong(), "Mismatch in post-rekey epoch word " + j);
    }
  }

  @Test
  void counterOverflowRollsLogicalTimestampCleanlyUnderConcurrency() throws Exception {
    long baseTs = 1_780_000_000_000L;
    MadpillarAesXaddGenerator gen = (MadpillarAesXaddGenerator) factory.create(() -> baseTs);
    gen.forceStateForTest(baseTs, MadpillarAesXaddGenerator.MAX_COUNTER - 10L);

    int threads = 8;
    int callsPerThread = 2_000;
    Set<String> seenSlots = ConcurrentHashMap.newKeySet(threads * callsPerThread);
    CountDownLatch start = new CountDownLatch(1);

    try (ExecutorService pool = Executors.newFixedThreadPool(threads)) {
      Future<?>[] fs = new Future<?>[threads];
      for (int t = 0; t < threads; t++) {
        final int tid = t;
        fs[t] =
            pool.submit(
                () -> {
                  try {
                    start.await();
                  } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    throw new RuntimeException(e);
                  }
                  byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH];
                  UUID prev = null;
                  for (int i = 0; i < callsPerThread; i++) {
                    UUID id;
                    if (((i + tid) & 1) == 0) {
                      id = gen.next();
                    } else {
                      gen.nextAscii(buf, 0);
                      id = UuidV7Order.parseStrictLowercaseAscii(buf, 0);
                    }
                    assertEquals(7, UuidV7Order.version(id));
                    assertEquals(2, UuidV7Order.variantBits(id));
                    long ts = UuidV7Order.timestampMillis(id);
                    assertTrue(ts == baseTs || ts == baseTs + 1L, "Unexpected ts: " + ts);
                    if (prev != null) {
                      assertTrue(UuidV7Order.compareUnsigned(prev, id) < 0);
                    }
                    String slotKey = ts + ":" + extractCounter42(id);
                    assertTrue(seenSlots.add(slotKey), "Duplicate slot on rollover: " + slotKey);
                    prev = id;
                  }
                });
      }
      start.countDown();
      for (Future<?> f : fs) {
        f.get(30, TimeUnit.SECONDS);
      }
    }
    assertEquals(threads * callsPerThread, seenSlots.size());
  }

  @Test
  void concurrentFinalSlotExhaustionProducesExactRemainingSlotsThenThrows() throws Exception {
    MadpillarAesXaddGenerator gen =
        (MadpillarAesXaddGenerator) factory.create(() -> UuidV7Order.MAX_TIMESTAMP);

    // Leave exactly 5 valid slots before terminal exhaustion
    gen.forceStateForTest(UuidV7Order.MAX_TIMESTAMP, MadpillarAesXaddGenerator.MAX_COUNTER - 5L);

    int threads = 8;
    int callsPerThread = 500;
    Set<String> seenSlots = ConcurrentHashMap.newKeySet(16);
    AtomicInteger exhaustedThrows = new AtomicInteger();
    CountDownLatch start = new CountDownLatch(1);

    try (ExecutorService pool = Executors.newFixedThreadPool(threads)) {
      Future<?>[] fs = new Future<?>[threads];
      for (int t = 0; t < threads; t++) {
        final int tid = t;
        fs[t] =
            pool.submit(
                () -> {
                  try {
                    start.await();
                  } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    throw new RuntimeException(e);
                  }
                  byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH + 4];
                  for (int i = 0; i < callsPerThread; i++) {
                    Arrays.fill(buf, (byte) 'X');
                    try {
                      UUID id;
                      if (((i + tid) & 1) == 0) {
                        id = gen.next();
                      } else {
                        gen.nextAscii(buf, 2);
                        id = UuidV7Order.parseStrictLowercaseAscii(buf, 2);
                      }
                      assertEquals(UuidV7Order.MAX_TIMESTAMP, UuidV7Order.timestampMillis(id));
                      String key = UuidV7Order.timestampMillis(id) + ":" + extractCounter42(id);
                      assertTrue(seenSlots.add(key), "Duplicate final slot: " + key);
                    } catch (IllegalStateException ex) {
                      assertTrue(
                          ex.getMessage().contains("exhausted"),
                          "Unexpected IllegalStateException: " + ex.getMessage());
                      if (((i + tid) & 1) != 0) {
                        for (byte b : buf) {
                          assertEquals((byte) 'X', b, "Exhausted nextAscii mutated buffer");
                        }
                      }
                      exhaustedThrows.incrementAndGet();
                    }
                  }
                });
      }
      start.countDown();
      for (Future<?> f : fs) {
        f.get(30, TimeUnit.SECONDS);
      }
    }

    assertEquals(5, seenSlots.size(), "Exactly 5 remaining slots must succeed");
    assertEquals(threads * callsPerThread - 5, exhaustedThrows.get());
  }

  @Test
  void contendedEpochLeapsAndClockErrorsPreserveExactCountsAndSlotUniqueness() throws Exception {
    AtomicLong clockCalls = new AtomicLong(0);
    long baseTs = 1_780_000_000_000L;
    LongSupplier chaoticClock =
        () -> {
          long c = clockCalls.getAndIncrement();
          long m = c % 9;
          if (m == 1 || m == 4) {
            return UuidV7Order.MAX_TIMESTAMP + 1L;
          }
          if (m == 5) {
            throw new IllegalArgumentException("injected clock failure");
          }
          if (m == 7) {
            return baseTs - 5_000L;
          }
          return baseTs + (c / 64) * 2_000_000L;
        };

    MadpillarAesXaddGenerator gen = (MadpillarAesXaddGenerator) factory.create(chaoticClock);
    int threads = 32;
    int callsPerThread = 2_000;
    int totalCalls = threads * callsPerThread; // 64,000
    Set<String> seenSlots = ConcurrentHashMap.newKeySet(totalCalls);
    AtomicInteger clockErrors = new AtomicInteger();
    AtomicInteger runtimeErrors = new AtomicInteger();
    CountDownLatch start = new CountDownLatch(1);

    try (ExecutorService pool = Executors.newFixedThreadPool(threads)) {
      Future<?>[] fs = new Future<?>[threads];
      for (int t = 0; t < threads; t++) {
        final int tid = t;
        fs[t] =
            pool.submit(
                () -> {
                  try {
                    start.await();
                  } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    throw new RuntimeException(e);
                  }
                  byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH + 4];
                  UUID prev = null;
                  for (int i = 0; i < callsPerThread; i++) {
                    try {
                      UUID id;
                      if (((i + tid) & 1) == 0) {
                        id = gen.next();
                      } else {
                        gen.nextAscii(buf, 2);
                        id = UuidV7Order.parseStrictLowercaseAscii(buf, 2);
                      }
                      assertEquals(7, UuidV7Order.version(id));
                      assertEquals(2, UuidV7Order.variantBits(id));
                      long ts = UuidV7Order.timestampMillis(id);
                      assertTrue(ts <= UuidV7Order.MAX_TIMESTAMP);
                      if (prev != null) {
                        assertTrue(UuidV7Order.compareUnsigned(prev, id) < 0);
                      }
                      String slotKey = ts + ":" + extractCounter42(id);
                      assertTrue(seenSlots.add(slotKey), "Duplicate slot: " + slotKey);
                      prev = id;
                    } catch (IllegalStateException ex) {
                      assertTrue(
                          ex.getMessage().contains("48-bit UUIDv7 timestamp range"),
                          "Unexpected IllegalStateException: " + ex.getMessage());
                      clockErrors.incrementAndGet();
                    } catch (IllegalArgumentException ex) {
                      assertEquals("injected clock failure", ex.getMessage());
                      runtimeErrors.incrementAndGet();
                    }
                  }
                });
      }
      start.countDown();
      for (Future<?> f : fs) {
        f.get(60, TimeUnit.SECONDS);
      }
    }

    // Exact deterministic partition of 64,000 invocations mod 9:
    // m in {1,4} -> 2/9 out-of-range (14,222), m == 5 -> 1/9 injected runtime (7,111), rest valid (42,667)
    int expectedClockErrors = 0;
    int expectedRuntimeErrors = 0;
    for (int c = 0; c < totalCalls; c++) {
      int m = c % 9;
      if (m == 1 || m == 4) {
        expectedClockErrors++;
      } else if (m == 5) {
        expectedRuntimeErrors++;
      }
    }
    int expectedSuccesses = totalCalls - expectedClockErrors - expectedRuntimeErrors;

    assertEquals(expectedSuccesses, seenSlots.size(), "Exact successful unique slot count");
    assertEquals(expectedClockErrors, clockErrors.get(), "Exact out-of-range clock error count");
    assertEquals(expectedRuntimeErrors, runtimeErrors.get(), "Exact injected runtime error count");
  }

  @Test
  void virtualThreadChurnProducesUniqueMonotonicIds() throws Exception {
    UuidV7Generator gen = factory.create(System::currentTimeMillis);
    Set<UUID> seen = ConcurrentHashMap.newKeySet(2_048);

    try (ExecutorService vexec = Executors.newVirtualThreadPerTaskExecutor()) {
      Future<?>[] fs = new Future<?>[2_000];
      for (int i = 0; i < fs.length; i++) {
        fs[i] =
            vexec.submit(
                () -> {
                  UUID id = gen.next();
                  assertTrue(seen.add(id), "Duplicate UUID under virtual thread churn: " + id);
                });
      }
      for (Future<?> f : fs) {
        f.get(30, TimeUnit.SECONDS);
      }
    }
    assertEquals(2_000, seen.size());
  }

  @Test
  void passesManifestBytecodeAuditAndAllFiveRuntimeLayers() throws Exception {
    Path repoRoot = Path.of("").toAbsolutePath();
    EntryLoader.EntryMetadata meta = EntryLoader.loadMetadata(repoRoot, "madpillar_aes_xadd");
    BytecodeAuditor.AuditResult audit =
        BytecodeAuditor.auditEntry(
            repoRoot.resolve("target/classes"), "madpillar_aes_xadd", meta.factoryClass());
    assertTrue(audit.classCount() >= 4);

    StructureSuite.verify(factory);
    ClockChaosSuite.verify(factory);
    ConcurrencySuite.verify(factory);
    DriftSuite.DriftReport drift = DriftSuite.verify(factory);
    assertTrue(drift.maxAheadMs() <= DriftSuite.MAX_AHEAD_MS);
    assertTrue(drift.minDeltaMs() >= -DriftSuite.MAX_BEHIND_MS);
    RandomnessSuite.RandomnessReport rand = RandomnessSuite.verify(factory);
    assertTrue(rand.counterInitEntropyBits() >= 7.0);
  }

  private static long extractCounter42(UUID id) {
    long hi12 = UuidV7Order.randA(id);
    long lo30 = (UuidV7Order.randB(id) >>> 32) & 0x3FFF_FFFFL;
    return (hi12 << 30) | lo30;
  }
}
