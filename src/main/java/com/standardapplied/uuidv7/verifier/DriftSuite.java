/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import java.util.ArrayList;
import java.util.List;
import java.util.SplittableRandom;
import java.util.UUID;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReference;

/**
 * Layer 4: Bounded wall-clock drift probe across both {@code next()} and {@code nextAscii()} on 1
 * thread and 8 threads, plus idle-resume freshness check.
 *
 * <p>Every sampled invocation is bracketed by {@code [wallBefore, wallAfter]} and MUST satisfy:
 *
 * <pre>
 *   wallBefore - 1 ms  <=  ts_uuid  <=  wallAfter + 50 ms
 * </pre>
 *
 * <p>Sampling uses randomized per-thread intervals (not fixed periods) and checks both bounds on
 * burst samples, post-burst samples, and idle-resume samples.
 */
public final class DriftSuite {

  public static final long MAX_AHEAD_MS = 50L;
  public static final long MAX_BEHIND_MS = 1L;
  private static final long BURST_DURATION_NS = 500_000_000L; // 500 ms per burst
  private static final int MIN_IDS_PER_BURST = 50_000;
  private static final long WORKER_TIMEOUT_SECONDS = 30L;

  public record DriftReport(long generated, long samples, long maxAheadMs, long minDeltaMs) {}

  private DriftSuite() {}

  public static DriftReport verify(UuidV7Factory factory) {
    DriftReport r1 = runBurst(factory.create(System::currentTimeMillis), 1, false);
    DriftReport r2 = runBurst(factory.create(System::currentTimeMillis), 8, false);
    DriftReport r3 = runBurst(factory.create(System::currentTimeMillis), 1, true);
    DriftReport r4 = runBurst(factory.create(System::currentTimeMillis), 8, true);
    verifyIdleResume(factory.create(System::currentTimeMillis));

    long totalGen = r1.generated() + r2.generated() + r3.generated() + r4.generated();
    long totalSamples = r1.samples() + r2.samples() + r3.samples() + r4.samples();
    long maxAhead =
        Math.max(
            Math.max(r1.maxAheadMs(), r2.maxAheadMs()),
            Math.max(r3.maxAheadMs(), r4.maxAheadMs()));
    long minDelta =
        Math.min(
            Math.min(r1.minDeltaMs(), r2.minDeltaMs()),
            Math.min(r3.minDeltaMs(), r4.minDeltaMs()));
    return new DriftReport(totalGen, totalSamples, maxAhead, minDelta);
  }

  private static DriftReport runBurst(UuidV7Generator gen, int threads, boolean asciiMode) {
    // Warmup & verify warmup doesn't already violate drift
    byte[] warmBuf = new byte[UuidV7Generator.ASCII_LENGTH];
    for (int i = 0; i < 5_000; i++) {
      if (asciiMode) {
        gen.nextAscii(warmBuf, 0);
      } else {
        gen.next();
      }
    }

    int minPerThread = Math.max(1, MIN_IDS_PER_BURST / threads);
    AtomicLong deadlineNs = new AtomicLong();
    AtomicLong totalGenerated = new AtomicLong();
    AtomicLong totalSamples = new AtomicLong();
    AtomicLong maxAhead = new AtomicLong(Long.MIN_VALUE);
    AtomicLong minDelta = new AtomicLong(Long.MAX_VALUE);
    AtomicReference<String> violation = new AtomicReference<>(null);

    ExecutorService pool = Executors.newFixedThreadPool(threads);
    CountDownLatch ready = new CountDownLatch(threads);
    CountDownLatch go = new CountDownLatch(1);
    List<Future<?>> futures = new ArrayList<>(threads);
    try {
      for (int t = 0; t < threads; t++) {
        final int tid = t;
        futures.add(
            pool.submit(
                () -> {
                  byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH];
                  SplittableRandom rng = new SplittableRandom(0x5A11_D000L + tid * 31L + (asciiMode ? 1 : 0));
                  try {
                    ready.countDown();
                    go.await();
                  } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    return;
                  }
                  long localDeadline = deadlineNs.get();
                  long count = 0;
                  long samples = 0;
                  long nextSampleAt = rng.nextInt(64, 512);
                  long localMaxAhead = Long.MIN_VALUE;
                  long localMinDelta = Long.MAX_VALUE;
                  long nextClockCheckAt = 1024;

                  while (violation.get() == null) {
                    if (count == nextSampleAt) {
                      long wallBefore = System.currentTimeMillis();
                      UUID id = invoke(gen, asciiMode, buf);
                      long wallAfter = System.currentTimeMillis();
                      count++;
                      samples++;
                      nextSampleAt = count + rng.nextInt(512, 1536);

                      long ts = UuidV7Order.timestampMillis(id);
                      long ahead = ts - wallAfter;
                      long behind = ts - wallBefore;
                      if (ahead > localMaxAhead) {
                        localMaxAhead = ahead;
                      }
                      if (behind < localMinDelta) {
                        localMinDelta = behind;
                      }

                      if (behind < -MAX_BEHIND_MS) {
                        violation.compareAndSet(
                            null,
                            "Stale timestamp detected: embedded ts="
                                + ts
                                + " is "
                                + behind
                                + " ms behind wallBefore="
                                + wallBefore
                                + " (limit -"
                                + MAX_BEHIND_MS
                                + " ms, ascii="
                                + asciiMode
                                + ", threads="
                                + threads
                                + ")");
                        break;
                      }
                      if (ahead > MAX_AHEAD_MS) {
                        violation.compareAndSet(
                            null,
                            "Timestamp runaway drift detected: embedded ts="
                                + ts
                                + " is +"
                                + ahead
                                + " ms ahead of wallAfter="
                                + wallAfter
                                + " (limit +"
                                + MAX_AHEAD_MS
                                + " ms, ascii="
                                + asciiMode
                                + ", threads="
                                + threads
                                + ", generated="
                                + count
                                + ")");
                        break;
                      }
                    } else {
                      invoke(gen, asciiMode, buf);
                      count++;
                    }

                    if (count >= nextClockCheckAt) {
                      nextClockCheckAt = count + 1024;
                      if (count >= minPerThread && System.nanoTime() >= localDeadline) {
                        break;
                      }
                    }
                  }
                  totalGenerated.addAndGet(count);
                  totalSamples.addAndGet(samples);
                  if (samples > 0) {
                    maxAhead.accumulateAndGet(localMaxAhead, Math::max);
                    minDelta.accumulateAndGet(localMinDelta, Math::min);
                  }
                }));
      }
      if (!ready.await(WORKER_TIMEOUT_SECONDS, TimeUnit.SECONDS)) {
        throw new VerificationFailure("Drift workers failed to start");
      }
      deadlineNs.set(System.nanoTime() + BURST_DURATION_NS);
      go.countDown();
      for (Future<?> f : futures) {
        f.get(WORKER_TIMEOUT_SECONDS, TimeUnit.SECONDS);
      }
    } catch (TimeoutException e) {
      throw new VerificationFailure("Drift burst timed out after " + WORKER_TIMEOUT_SECONDS + "s");
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new VerificationFailure("Drift verification interrupted");
    } catch (ExecutionException e) {
      Throwable cause = e.getCause();
      if (cause instanceof VerificationFailure vf) {
        throw vf;
      }
      throw new VerificationFailure("Drift worker threw: " + cause);
    } finally {
      pool.shutdownNow();
    }

    if (violation.get() != null) {
      throw new VerificationFailure(violation.get());
    }
    if (totalSamples.get() == 0) {
      throw new VerificationFailure("Drift burst recorded zero samples");
    }

    // Post-burst bracketed check (both lower and upper bounds!)
    byte[] postBuf = new byte[UuidV7Generator.ASCII_LENGTH];
    long wallBefore = System.currentTimeMillis();
    UUID last = invoke(gen, asciiMode, postBuf);
    long wallAfter = System.currentTimeMillis();
    long lastTs = UuidV7Order.timestampMillis(last);
    long endBehind = lastTs - wallBefore;
    long endAhead = lastTs - wallAfter;
    if (endBehind < -MAX_BEHIND_MS) {
      throw new VerificationFailure(
          "Post-burst timestamp is "
              + endBehind
              + " ms behind wallBefore (limit -"
              + MAX_BEHIND_MS
              + " ms, ascii="
              + asciiMode
              + ", threads="
              + threads
              + ")");
    }
    if (endAhead > MAX_AHEAD_MS) {
      throw new VerificationFailure(
          "Post-burst timestamp is +"
              + endAhead
              + " ms ahead of wallAfter (limit +"
              + MAX_AHEAD_MS
              + " ms, ascii="
              + asciiMode
              + ", threads="
              + threads
              + ")");
    }

    return new DriftReport(
        totalGenerated.get(),
        totalSamples.get() + 1,
        Math.max(maxAhead.get(), endAhead),
        Math.min(minDelta.get(), endBehind));
  }

  /** Catches operation-count clock caches that go stale after an idle pause. */
  private static void verifyIdleResume(UuidV7Generator gen) {
    gen.next();
    try {
      Thread.sleep(30);
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new VerificationFailure("Idle-resume sleep interrupted");
    }
    long before = System.currentTimeMillis();
    UUID afterIdle = gen.next();
    long after = System.currentTimeMillis();
    long ts = UuidV7Order.timestampMillis(afterIdle);
    if (ts < before - MAX_BEHIND_MS || ts > after + MAX_AHEAD_MS) {
      throw new VerificationFailure(
          "Idle-resume clock staleness/drift violation: ts="
              + ts
              + " outside ["
              + (before - MAX_BEHIND_MS)
              + ", "
              + (after + MAX_AHEAD_MS)
              + "] after 30 ms pause");
    }

    byte[] buf = new byte[UuidV7Generator.ASCII_LENGTH];
    try {
      Thread.sleep(30);
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new VerificationFailure("Idle-resume sleep interrupted");
    }
    long before2 = System.currentTimeMillis();
    gen.nextAscii(buf, 0);
    long after2 = System.currentTimeMillis();
    UUID afterIdleAscii = UuidV7Order.parseStrictLowercaseAscii(buf, 0);
    long ts2 = UuidV7Order.timestampMillis(afterIdleAscii);
    if (ts2 < before2 - MAX_BEHIND_MS || ts2 > after2 + MAX_AHEAD_MS) {
      throw new VerificationFailure(
          "Idle-resume nextAscii() clock staleness/drift violation: ts="
              + ts2
              + " outside ["
              + (before2 - MAX_BEHIND_MS)
              + ", "
              + (after2 + MAX_AHEAD_MS)
              + "] after 30 ms pause");
    }
  }

  private static UUID invoke(UuidV7Generator gen, boolean asciiMode, byte[] buf) {
    if (!asciiMode) {
      return gen.next();
    }
    gen.nextAscii(buf, 0);
    return UuidV7Order.parseStrictLowercaseAscii(buf, 0);
  }
}
