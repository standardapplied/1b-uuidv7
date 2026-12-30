/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.bench;

/**
 * Fixed-size, zero-allocation log-linear nanosecond latency histogram.
 *
 * <p>Uses 545 {@code long} buckets (4,360 bytes of array payload): 16 linear sub-buckets per
 * power-of-2 octave across 34 octaves (covering {@code 0 ns} through {@code 2^37 - 1 ns ≈ 137.4 s})
 * plus one overflow bucket. Percentile queries return the inclusive upper bound of the matching
 * bucket (or {@link #maxNs()} when falling in the overflow bucket).
 */
public final class LatencyHistogram {

  private static final int SUB_BUCKETS_SHIFT = 4; // 16 linear sub-buckets per octave
  private static final int SUB_BUCKETS = 1 << SUB_BUCKETS_SHIFT;
  private static final int OCTAVES = 34; // covers 0 .. 2^37 - 1 ns (~137.44 seconds)
  static final int TOTAL_BUCKETS = SUB_BUCKETS * OCTAVES + 1; // 545 buckets

  private final long[] counts = new long[TOTAL_BUCKETS];
  private long totalCount = 0;
  private long maxNs = 0;

  public void record(long nanos) {
    long v = Math.max(0L, nanos);
    totalCount++;
    if (v > maxNs) {
      maxNs = v;
    }
    counts[bucketOf(v)]++;
  }

  public void merge(LatencyHistogram other) {
    this.totalCount += other.totalCount;
    if (other.maxNs > this.maxNs) {
      this.maxNs = other.maxNs;
    }
    for (int i = 0; i < TOTAL_BUCKETS; i++) {
      this.counts[i] += other.counts[i];
    }
  }

  public long percentileNs(double p) {
    if (Double.isNaN(p) || p < 0.0 || p > 1.0) {
      throw new IllegalArgumentException("Percentile must be in [0.0, 1.0], got " + p);
    }
    if (totalCount == 0) {
      return 0;
    }
    long target = Math.max(1L, (long) Math.ceil(totalCount * p));
    long acc = 0;
    for (int i = 0; i < TOTAL_BUCKETS; i++) {
      acc += counts[i];
      if (acc >= target) {
        return Math.min(maxNs, inclusiveUpperBoundOf(i));
      }
    }
    return maxNs;
  }

  public long maxNs() {
    return maxNs;
  }

  public long totalCount() {
    return totalCount;
  }

  static int bucketOf(long v) {
    if (v < SUB_BUCKETS) {
      return (int) v;
    }
    int msb = 63 - Long.numberOfLeadingZeros(v);
    int octave = msb - SUB_BUCKETS_SHIFT + 1;
    if (octave >= OCTAVES) {
      return TOTAL_BUCKETS - 1;
    }
    int shift = msb - SUB_BUCKETS_SHIFT;
    int sub = (int) ((v >>> shift) & (SUB_BUCKETS - 1));
    return octave * SUB_BUCKETS + sub;
  }

  long inclusiveUpperBoundOf(int bucket) {
    if (bucket < SUB_BUCKETS) {
      return bucket;
    }
    if (bucket >= TOTAL_BUCKETS - 1) {
      return maxNs;
    }
    int octave = bucket / SUB_BUCKETS;
    int sub = bucket % SUB_BUCKETS;
    int shift = octave - 1;
    return (((long) (SUB_BUCKETS + sub + 1)) << shift) - 1L;
  }
}
