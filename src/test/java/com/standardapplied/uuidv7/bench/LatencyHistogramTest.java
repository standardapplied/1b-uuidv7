/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.bench;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import org.junit.jupiter.api.Test;

class LatencyHistogramTest {

  @Test
  void emptyAndSingleValuePercentiles() {
    LatencyHistogram h = new LatencyHistogram();
    assertEquals(0L, h.percentileNs(0.5));
    assertEquals(0L, h.maxNs());

    h.record(0L);
    assertEquals(0L, h.percentileNs(0.99));

    LatencyHistogram h16 = new LatencyHistogram();
    h16.record(16L);
    // Exact inclusive upper bound for value 16 (octave 1, sub 0, covers [16..16])
    assertEquals(16L, h16.percentileNs(1.0));
  }

  @Test
  void bucketBoundariesAreMonotonicAndInclusive() {
    LatencyHistogram h = new LatencyHistogram();
    long[] samples = {0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 1_000, 1_000_000, 10_000_000_000L};
    int prevBucket = -1;
    for (long v : samples) {
      int b = LatencyHistogram.bucketOf(v);
      assertTrue(b >= prevBucket, "Bucket decreased at " + v);
      prevBucket = b;
      h.record(v);
      long ub = h.inclusiveUpperBoundOf(b);
      assertTrue(ub >= v, "Upper bound " + ub + " < recorded value " + v);
    }
    assertEquals(samples.length, h.totalCount());
    assertEquals(10_000_000_000L, h.maxNs());
  }

  @Test
  void overflowBucketReportsActualMaxNs() {
    LatencyHistogram h = new LatencyHistogram();
    long huge = 200_000_000_000L; // 200 seconds (> 2^37 ns overflow threshold)
    h.record(huge);
    assertEquals(LatencyHistogram.TOTAL_BUCKETS - 1, LatencyHistogram.bucketOf(huge));
    assertEquals(huge, h.percentileNs(0.999));
  }

  @Test
  void mergeCombinesCountsAndMax() {
    LatencyHistogram a = new LatencyHistogram();
    LatencyHistogram b = new LatencyHistogram();
    for (int i = 0; i < 100; i++) {
      a.record(100);
      b.record(500);
    }
    a.merge(b);
    assertEquals(200, a.totalCount());
    assertEquals(500, a.maxNs());
    assertTrue(a.percentileNs(0.50) <= 105);
    assertTrue(a.percentileNs(0.99) >= 500);
    assertThrows(IllegalArgumentException.class, () -> a.percentileNs(1.1));
    assertThrows(IllegalArgumentException.class, () -> a.percentileNs(Double.NaN));
  }
}
