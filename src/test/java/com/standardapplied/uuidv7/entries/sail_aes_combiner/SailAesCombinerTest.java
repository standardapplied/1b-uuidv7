/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.entries.sail_aes_combiner;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import com.standardapplied.uuidv7.entries.sail_aes_combiner.SailAesCombinerFactory.SailAesCombinerGenerator;
import com.standardapplied.uuidv7.entries.sail_aes_combiner.SailAesCombinerFactory.SailAesCombinerGenerator.AesCtrCsprng;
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

class SailAesCombinerTest {

  private final SailAesCombinerFactory factory = new SailAesCombinerFactory();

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
        SailAesCombinerGenerator.formatAsciiSwar(vec[0], vec[1], buf, offset);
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
  void aesCtrCsprngMatchesIndependentJceReferenceAcrossRekeyEpoch() throws Exception {
    byte[] key = new byte[32];
    byte[] iv = new byte[16];
    for (int i = 0; i < 32; i++) {
      key[i] = (byte) (i * 7 + 3);
    }
    for (int i = 0; i < 16; i++) {
      iv[i] = (byte) (i * 13 + 5);
    }

    AesCtrCsprng sut = new AesCtrCsprng(key, iv);

    // Independent JCE reference cipher reproducing 255 full 16 KiB buffers + rekey at refill 256
    Cipher ref = Cipher.getInstance("AES/CTR/NoPadding");
    ref.init(Cipher.ENCRYPT_MODE, new SecretKeySpec(key, "AES"), new IvParameterSpec(iv));
    byte[] zeros = new byte[AesCtrCsprng.BUF_SIZE];
    byte[] refBuf = new byte[AesCtrCsprng.BUF_SIZE];

    // Check first 255 buffers (spot-check every buffer, full-check buffer 0 and buffer 254)
    for (int b = 0; b < 255; b++) {
      ref.update(zeros, 0, zeros.length, refBuf, 0);
      ByteBuffer bb = ByteBuffer.wrap(refBuf).order(ByteOrder.LITTLE_ENDIAN);
      for (int j = 0; j < AesCtrCsprng.BUF_SIZE / 8; j++) {
        long expected = bb.getLong();
        long actual = sut.nextLong();
        if (b == 0 || b == 254 || j == 0) {
          assertEquals(expected, actual, "Mismatch at buffer " + b + " word " + j);
        }
      }
    }

    // Refill 256: first 48 bytes become the new key (32B) + IV (16B) and are skipped!
    ref.update(zeros, 0, zeros.length, refBuf, 0);
    byte[] nextKey = Arrays.copyOfRange(refBuf, 0, 32);
    byte[] nextIv = Arrays.copyOfRange(refBuf, 32, 48);
    ByteBuffer postRekeyBb = ByteBuffer.wrap(refBuf).order(ByteOrder.LITTLE_ENDIAN);
    postRekeyBb.position(48);
    for (int j = 0; j < (AesCtrCsprng.BUF_SIZE - 48) / 8; j++) {
      assertEquals(postRekeyBb.getLong(), sut.nextLong(), "Mismatch in rekey buffer word " + j);
    }

    // Next refill (buffer 257) MUST come from the rekeyed AES-256-CTR cipher!
    ref.init(Cipher.ENCRYPT_MODE, new SecretKeySpec(nextKey, "AES"), new IvParameterSpec(nextIv));
    ref.update(zeros, 0, zeros.length, refBuf, 0);
    ByteBuffer nextEpochBb = ByteBuffer.wrap(refBuf).order(ByteOrder.LITTLE_ENDIAN);
    for (int j = 0; j < 64; j++) {
      assertEquals(nextEpochBb.getLong(), sut.nextLong(), "Mismatch in post-rekey epoch word " + j);
    }
  }

  @Test
  void threadChurnDoesNotLeakOrStrandFixedPublicationSlots() throws Exception {
    SailAesCombinerGenerator gen =
        (SailAesCombinerGenerator) factory.create(System::currentTimeMillis);

    // 2,000 short-lived virtual threads each call next() once
    try (ExecutorService vexec = Executors.newVirtualThreadPerTaskExecutor()) {
      Future<?>[] fs = new Future<?>[2_000];
      for (int i = 0; i < fs.length; i++) {
        fs[i] = vexec.submit(gen::next);
      }
      for (Future<?> f : fs) {
        f.get(30, TimeUnit.SECONDS);
      }
    }
    assertEquals(0, gen.countNonFreeSlots(), "All 64 publication slots must return to FREE");

    // Follow-up 2-thread burst must produce 100% unique, per-thread monotonic IDs with clean pool
    Set<UUID> seen = ConcurrentHashMap.newKeySet(200_000);
    try (ExecutorService pool = Executors.newFixedThreadPool(2)) {
      Runnable worker =
          () -> {
            UUID prev = null;
            for (int i = 0; i < 100_000; i++) {
              UUID id = gen.next();
              if (prev != null) {
                assertTrue(
                    UuidV7Order.compareUnsigned(prev, id) < 0,
                    "Per-thread monotonicity violated after churn");
              }
              assertTrue(seen.add(id), "Duplicate UUID after thread churn: " + id);
              prev = id;
            }
          };
      Future<?> f1 = pool.submit(worker);
      Future<?> f2 = pool.submit(worker);
      f1.get(30, TimeUnit.SECONDS);
      f2.get(30, TimeUnit.SECONDS);
    }
    assertEquals(200_000, seen.size());
    assertEquals(0, gen.countNonFreeSlots(), "All 64 publication slots must return to FREE");
  }

  @Test
  void contendedClockErrorsAndExceptionsNeverCorruptOrLeakSlots() throws Exception {
    // Alternating valid timestamps, out-of-range ERR_CLOCK readings, and thrown clock exceptions
    // with > 64 threads (exceeding the 64-slot pool) forces heavy slot reuse and verifies
    // uniqueness on the (timestamp, counter) slot pair itself (not masked by random bits).
    AtomicLong clockCalls = new AtomicLong(0);
    long baseTs = 1_780_000_000_000L;
    LongSupplier chaoticClock =
        () -> {
          long c = clockCalls.getAndIncrement();
          long m = c % 7;
          if (m == 1 || m == 4) {
            return UuidV7Order.MAX_TIMESTAMP + 1L; // triggers ERR_CLOCK on contended waiters
          }
          if (m == 5) {
            throw new IllegalArgumentException("injected clock failure");
          }
          return baseTs + (c / 16);
        };

    SailAesCombinerGenerator gen = (SailAesCombinerGenerator) factory.create(chaoticClock);
    int threads = 96; // > 64 slots to force immediate pool recycling across threads
    int callsPerThread = 2_000;
    // Key by (48-bit timestamp << 24 | 24-bit counter) packed via msb/lsb slot fields
    Set<String> seenSlots = ConcurrentHashMap.newKeySet(threads * callsPerThread);
    AtomicInteger clockErrors = new AtomicInteger();
    AtomicInteger runtimeErrors = new AtomicInteger();
    CountDownLatch start = new CountDownLatch(1);

    try (ExecutorService pool = Executors.newFixedThreadPool(threads)) {
      Future<?>[] fs = new Future<?>[threads];
      for (int t = 0; t < threads; t++) {
        fs[t] =
            pool.submit(
                () -> {
                  try {
                    start.await();
                  } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    throw new RuntimeException(e);
                  }
                  UUID prev = null;
                  for (int i = 0; i < callsPerThread; i++) {
                    try {
                      UUID id = gen.next();
                      assertEquals(7, UuidV7Order.version(id));
                      assertEquals(2, UuidV7Order.variantBits(id));
                      long ts = UuidV7Order.timestampMillis(id);
                      assertTrue(ts <= UuidV7Order.MAX_TIMESTAMP);
                      int cnt =
                          (UuidV7Order.randA(id) << 12)
                              | (int) ((UuidV7Order.randB(id) >>> 50) & 0xFFFL);
                      if (prev != null) {
                        assertTrue(
                            UuidV7Order.compareUnsigned(prev, id) < 0,
                            "Per-thread monotonicity violated under chaotic clock");
                      }
                      String slotKey = ts + ":" + cnt;
                      assertTrue(
                          seenSlots.add(slotKey),
                          "Duplicate (timestamp, counter) slot under slot reuse + errors: "
                              + slotKey);
                      prev = id;
                    } catch (IllegalStateException expected) {
                      clockErrors.incrementAndGet();
                    } catch (IllegalArgumentException expected) {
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

    assertTrue(seenSlots.size() > 30_000, "Expected substantial successes, got " + seenSlots.size());
    assertTrue(clockErrors.get() > 1_000, "Expected contended ERR_CLOCK throws, got " + clockErrors);
    assertTrue(runtimeErrors.get() > 100, "Expected clock exception cancellations");
    assertEquals(0, gen.countNonFreeSlots(), "No slot may remain stranded after errors/exceptions");
  }

  @Test
  void exhaustionAtMaxTimestampThrowsAndLeavesAsciiBufferUntouched() throws Exception {
    SailAesCombinerGenerator gen =
        (SailAesCombinerGenerator) factory.create(() -> UuidV7Order.MAX_TIMESTAMP);

    // Advance directly near MAX_COUNTER (package-private inherited StateHolder field)
    UUID first = gen.next();
    assertEquals(UuidV7Order.MAX_TIMESTAMP, UuidV7Order.timestampMillis(first));
    gen.counter = (1 << 24) - 4; // 3 valid slots left: MAX_COUNTER-3, -2, -1

    UUID prev = first;
    for (int i = 0; i < 3; i++) {
      UUID id = gen.next();
      assertTrue(UuidV7Order.compareUnsigned(prev, id) < 0);
      prev = id;
    }

    // Next call must throw IllegalStateException and stay exhausted
    assertThrows(IllegalStateException.class, gen::next);
    assertThrows(IllegalStateException.class, gen::next);

    // nextAscii must throw without touching the caller buffer
    byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH + 4];
    Arrays.fill(buf, (byte) 'X');
    assertThrows(IllegalStateException.class, () -> gen.nextAscii(buf, 2));
    for (byte b : buf) {
      assertEquals((byte) 'X', b, "Exhausted nextAscii must not mutate caller buffer");
    }

    // Contended 8-thread calls while exhausted must all throw cleanly and free every slot
    try (ExecutorService pool = Executors.newFixedThreadPool(8)) {
      Future<?>[] fs = new Future<?>[8];
      for (int t = 0; t < 8; t++) {
        fs[t] =
            pool.submit(
                () -> {
                  for (int i = 0; i < 1_000; i++) {
                    assertThrows(IllegalStateException.class, gen::next);
                  }
                });
      }
      for (Future<?> f : fs) {
        f.get(15, TimeUnit.SECONDS);
      }
    }
    assertEquals(0, gen.countNonFreeSlots(), "All slots must return to FREE after exhaustion");
  }

  @Test
  void passesManifestBytecodeAuditAndAllFiveRuntimeLayers() throws Exception {
    Path repoRoot = Path.of("").toAbsolutePath();
    EntryLoader.EntryMetadata meta = EntryLoader.loadMetadata(repoRoot, "sail_aes_combiner");
    BytecodeAuditor.AuditResult audit =
        BytecodeAuditor.auditEntry(
            repoRoot.resolve("target/classes"), "sail_aes_combiner", meta.factoryClass());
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
}
