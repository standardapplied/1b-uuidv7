/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.UUID;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;
import java.util.concurrent.atomic.AtomicLong;

/**
 * Layer 5: Empirical randomness sanity checks across {@code next()}, {@code nextAscii()},
 * multi-threaded streams, and post-warmup slices.
 *
 * <p><strong>Important scope note:</strong> Statistical tests detect conspicuous defects (zeroed
 * bits, deterministic counter resets, counters disguised as random bits, stale RNG buffers, shared
 * cross-instance seeds), but <em>cannot</em> prove cryptographic unpredictability on their own.
 * Approved CSPRNG provenance is enforced jointly by {@link BytecodeAuditor} (blocking non-crypto
 * JDK PRNGs) and mandatory human cryptographic code review for leaderboard entries.
 */
public final class RandomnessSuite {

  private static final int SAMPLE_COUNT = 262_144; // 1 MiB of lower-32-bit random output
  private static final int ASCII_SAMPLE_COUNT = 131_072; // 512 KiB of lower-32-bit ASCII output

  public record RandomnessReport(
      double counterInitEntropyBits,
      double maxBitZScore,
      double byteChiSquared,
      double maxXorBitZScore,
      double lag1Autocorr) {}

  private RandomnessSuite() {}

  public static RandomnessReport verify(UuidV7Factory factory) {
    double initEntropy = verifyCounterInitDiversity(factory);
    verifyCrossInstanceIndependence(factory);

    // Battery on next() including a late-run slice after 250k warmup calls
    UuidV7Generator nextGen = factory.create(System::currentTimeMillis);
    for (int i = 0; i < 250_000; i++) {
      nextGen.next();
    }
    RandomnessReport nextReport = verifyStreamBattery(nextGen, false, SAMPLE_COUNT, initEntropy);

    // Battery on nextAscii() so an independent ASCII path cannot bypass randomness checks
    UuidV7Generator asciiGen = factory.create(System::currentTimeMillis);
    byte[] warmBuf = new byte[UuidV7Generator.ASCII_LENGTH];
    for (int i = 0; i < 100_000; i++) {
      asciiGen.nextAscii(warmBuf, 0);
    }
    RandomnessReport asciiReport =
        verifyStreamBattery(asciiGen, true, ASCII_SAMPLE_COUNT, initEntropy);

    // Multi-threaded stream independence check (catches threads sharing one unsynchronized RNG seed)
    verifyConcurrentStreamIndependence(factory.create(System::currentTimeMillis));

    return new RandomnessReport(
        initEntropy,
        Math.max(nextReport.maxBitZScore(), asciiReport.maxBitZScore()),
        Math.max(nextReport.byteChiSquared(), asciiReport.byteChiSquared()),
        Math.max(nextReport.maxXorBitZScore(), asciiReport.maxXorBitZScore()),
        Math.max(Math.abs(nextReport.lag1Autocorr()), Math.abs(asciiReport.lag1Autocorr())));
  }

  /**
   * Verifies that fresh millisecond ticks initialize {@code rand_a} with randomized bits rather
   * than deterministically resetting to 0 (per RULES.md §5).
   */
  private static double verifyCounterInitDiversity(UuidV7Factory factory) {
    int ticks = 512;
    AtomicLong clock = new AtomicLong(1_780_000_000_000L);
    UuidV7Generator gen = factory.create(clock::get);
    byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH];

    Map<Integer, Integer> randACounts = new HashMap<>();
    for (int i = 0; i < ticks; i++) {
      clock.set(1_780_000_000_000L + i);
      UUID id;
      if ((i & 1) == 0) {
        id = gen.next();
      } else {
        gen.nextAscii(buf, 0);
        id = UuidV7Order.parseStrictLowercaseAscii(buf, 0);
      }
      int randA = UuidV7Order.randA(id);
      randACounts.merge(randA, 1, Integer::sum);
    }

    double entropy = 0.0;
    for (int c : randACounts.values()) {
      double p = (double) c / ticks;
      entropy -= p * (Math.log(p) / Math.log(2.0));
    }

    if (randACounts.size() < 200 || entropy < 7.0) {
      throw new VerificationFailure(
          String.format(
              "Counter initialization lacks required diversity across %d fresh ms ticks:"
                  + " distinct rand_a=%d (need >=200), empirical Shannon H=%.2f bits (need >=7.0)."
                  + " Do not deterministically reset counter to 0 on fresh timestamps.",
              ticks, randACounts.size(), entropy));
    }
    return entropy;
  }

  /** Verifies two freshly created instances at identical frozen timestamp produce independent IDs. */
  private static void verifyCrossInstanceIndependence(UuidV7Factory factory) {
    long fixedTs = 1_780_123_456_000L;
    UuidV7Generator g1 = factory.create(() -> fixedTs);
    UuidV7Generator g2 = factory.create(() -> fixedTs);
    byte[] buf1 = new byte[UuidV7Generator.ASCII_LENGTH];
    byte[] buf2 = new byte[UuidV7Generator.ASCII_LENGTH];

    Set<UUID> seen = new HashSet<>(2_048);
    long totalLow32Hamming = 0;
    int pairs = 1_000;
    for (int i = 0; i < pairs; i++) {
      UUID a;
      UUID b;
      if ((i & 1) == 0) {
        a = g1.next();
        b = g2.next();
      } else {
        g1.nextAscii(buf1, 0);
        g2.nextAscii(buf2, 0);
        a = UuidV7Order.parseStrictLowercaseAscii(buf1, 0);
        b = UuidV7Order.parseStrictLowercaseAscii(buf2, 0);
      }
      if (!seen.add(a) || !seen.add(b)) {
        throw new VerificationFailure(
            "Cross-instance collision at identical frozen timestamp (instances may share RNG seed)!");
      }
      int lowA = (int) a.getLeastSignificantBits();
      int lowB = (int) b.getLeastSignificantBits();
      totalLow32Hamming += Integer.bitCount(lowA ^ lowB);
    }
    double meanLow32Hamming = (double) totalLow32Hamming / pairs;
    if (meanLow32Hamming < 13.5 || meanLow32Hamming > 18.5) {
      throw new VerificationFailure(
          String.format(
              "Cross-instance lower-32-bit Hamming distance abnormal: %.2f (expected ~16.0)",
              meanLow32Hamming));
    }

    long totalRandAHamming = 0;
    int instPairs = 200;
    for (int i = 0; i < instPairs; i++) {
      final long tick = fixedTs + i;
      UUID a = factory.create(() -> tick).next();
      UUID b = factory.create(() -> tick).next();
      totalRandAHamming += Integer.bitCount(UuidV7Order.randA(a) ^ UuidV7Order.randA(b));
    }
    double meanRandAHamming = (double) totalRandAHamming / instPairs;
    if (meanRandAHamming < 3.5 || meanRandAHamming > 8.5) {
      throw new VerificationFailure(
          String.format(
              "Cross-instance rand_a Hamming distance abnormal: %.2f (expected ~5.5-6.0)",
              meanRandAHamming));
    }
  }

  /** Verifies per-thread lower-32-bit streams on one shared instance are mutually independent. */
  private static void verifyConcurrentStreamIndependence(UuidV7Generator gen) {
    int threads = 4;
    int perThread = 16_384;
    int[][] streams = new int[threads][perThread];

    ExecutorService pool = Executors.newFixedThreadPool(threads);
    List<Future<?>> futures = new ArrayList<>(threads);
    try {
      for (int t = 0; t < threads; t++) {
        final int tid = t;
        futures.add(
            pool.submit(
                () -> {
                  byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH];
                  for (int i = 0; i < perThread; i++) {
                    UUID id;
                    if ((tid & 1) == 0) {
                      id = gen.next();
                    } else {
                      gen.nextAscii(buf, 0);
                      id = UuidV7Order.parseStrictLowercaseAscii(buf, 0);
                    }
                    streams[tid][i] = (int) id.getLeastSignificantBits();
                  }
                }));
      }
      for (Future<?> f : futures) {
        f.get(30, TimeUnit.SECONDS);
      }
    } catch (TimeoutException | InterruptedException | ExecutionException e) {
      throw new VerificationFailure("Concurrent randomness check failed: " + e);
    } finally {
      pool.shutdownNow();
    }

    // Compare pairwise cross-thread Hamming distance on lower 32 bits
    for (int a = 0; a < threads; a++) {
      for (int b = a + 1; b < threads; b++) {
        long hamming = 0;
        for (int i = 0; i < perThread; i++) {
          hamming += Integer.bitCount(streams[a][i] ^ streams[b][i]);
        }
        double mean = (double) hamming / perThread;
        if (mean < 15.0 || mean > 17.0) {
          throw new VerificationFailure(
              String.format(
                  "Cross-thread lower-32-bit Hamming distance abnormal between threads %d and %d: %.2f",
                  a, b, mean));
        }
      }
    }
  }

  /**
   * Statistical sanity battery on the guaranteed lower 32 random bits of consecutive UUIDs.
   *
   * <p>Checks per-bit monobit balance, per-byte-position Chi-squared uniformity, adjacent-UUID XOR
   * transition balance, and exact lag-1 Pearson autocorrelation.
   */
  private static RandomnessReport verifyStreamBattery(
      UuidV7Generator gen, boolean asciiMode, int count, double initEntropy) {
    String label = asciiMode ? "nextAscii()" : "next()";
    byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH];

    int[] bitOnes = new int[32];
    int[] xorBitOnes = new int[32];
    int[][] byteFreq = new int[4][256]; // separate frequency table per byte lane

    double sumX = 0.0;
    double sumY = 0.0;
    double sumX2 = 0.0;
    double sumY2 = 0.0;
    double sumXY = 0.0;

    int prev = 0;
    for (int i = 0; i < count; i++) {
      UUID id;
      if (asciiMode) {
        gen.nextAscii(buf, 0);
        id = UuidV7Order.parseStrictLowercaseAscii(buf, 0);
      } else {
        id = gen.next();
      }
      int low32 = (int) id.getLeastSignificantBits();

      for (int b = 0; b < 32; b++) {
        bitOnes[b] += (low32 >>> b) & 1;
      }

      byteFreq[0][low32 & 0xFF]++;
      byteFreq[1][(low32 >>> 8) & 0xFF]++;
      byteFreq[2][(low32 >>> 16) & 0xFF]++;
      byteFreq[3][(low32 >>> 24) & 0xFF]++;

      if (i > 0) {
        int xor = low32 ^ prev;
        for (int b = 0; b < 32; b++) {
          xorBitOnes[b] += (xor >>> b) & 1;
        }
        double x = Integer.toUnsignedLong(low32) / 4294967296.0;
        double y = Integer.toUnsignedLong(prev) / 4294967296.0;
        sumX += x;
        sumY += y;
        sumX2 += x * x;
        sumY2 += y * y;
        sumXY += x * y;
      }
      prev = low32;
    }

    // 1. Per-bit monobit Z-score (threshold 5.5)
    double expectedBit = count / 2.0;
    double stdBit = Math.sqrt(count / 4.0);
    double maxBitZ = 0.0;
    for (int b = 0; b < 32; b++) {
      double z = Math.abs(bitOnes[b] - expectedBit) / stdBit;
      if (z > maxBitZ) {
        maxBitZ = z;
      }
      if (z > 5.5) {
        throw new VerificationFailure(
            String.format(
                "%s lower-32 random bit %d failed monobit frequency test: ones=%d/%d (Z=%.2f > 5.5)",
                label, b, bitOnes[b], count, z));
      }
    }

    // 2. Per-byte-lane Chi-squared uniformity (df = 255, threshold 375 per lane)
    double expectedByte = count / 256.0;
    double maxChiSq = 0.0;
    for (int lane = 0; lane < 4; lane++) {
      double chiSq = 0.0;
      for (int v = 0; v < 256; v++) {
        double diff = byteFreq[lane][v] - expectedByte;
        chiSq += (diff * diff) / expectedByte;
      }
      if (chiSq > maxChiSq) {
        maxChiSq = chiSq;
      }
      if (chiSq > 375.0) {
        throw new VerificationFailure(
            String.format(
                "%s lower-32 byte lane %d failed Chi-squared uniformity test: chi2=%.1f (limit 375.0)",
                label, lane, chiSq));
      }
    }

    // 3. Adjacent-ID XOR bit transition balance (catches counters masquerading as random bits)
    double expectedXor = (count - 1) / 2.0;
    double stdXor = Math.sqrt((count - 1) / 4.0);
    double maxXorZ = 0.0;
    for (int b = 0; b < 32; b++) {
      double z = Math.abs(xorBitOnes[b] - expectedXor) / stdXor;
      if (z > maxXorZ) {
        maxXorZ = z;
      }
      if (z > 5.5) {
        throw new VerificationFailure(
            String.format(
                "%s adjacent-UUID XOR bit %d failed transition balance test: ones=%d/%d (Z=%.2f > 5.5)."
                    + " Lower 32 bits must be fresh CSPRNG output, not a counter.",
                label, b, xorBitOnes[b], count - 1, z));
      }
    }

    // 4. Exact lag-1 Pearson autocorrelation
    int n = count - 1;
    double meanX = sumX / n;
    double meanY = sumY / n;
    double varX = (sumX2 / n) - meanX * meanX;
    double varY = (sumY2 / n) - meanY * meanY;
    double cov = (sumXY / n) - meanX * meanY;
    double denom = Math.sqrt(Math.max(0.0, varX * varY));
    double autocorr = denom > 0.0 ? cov / denom : 1.0;
    if (Math.abs(autocorr) > 0.025) {
      throw new VerificationFailure(
          String.format(
              "%s lower-32 random stream failed lag-1 autocorrelation test: r=%.5f (limit +-0.025)",
              label, autocorr));
    }

    return new RandomnessReport(initEntropy, maxBitZ, maxChiSq, maxXorZ, autocorr);
  }
}
