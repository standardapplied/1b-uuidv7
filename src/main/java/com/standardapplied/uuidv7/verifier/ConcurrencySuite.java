/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.SplittableRandom;
import java.util.UUID;
import java.util.concurrent.Callable;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.CyclicBarrier;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReference;

/**
 * Layer 3: Concurrent uniqueness, per-thread monotonicity, atomic-max real-time happens-before
 * handoffs, instrumented invocation/response history linearizability checking, phase-barrier
 * ordering, concurrent first-call initialization, and concurrent adversarial clock chaos.
 */
public final class ConcurrencySuite {

  private static final long WORKER_TIMEOUT_SECONDS = 30L;

  private ConcurrencySuite() {}

  public static void verify(UuidV7Factory factory) {
    verifyConcurrentFirstInitialization(factory);
    verifyConcurrentUniquenessAndPerThreadOrder(factory.create(System::currentTimeMillis), 8, 100_000);
    verifyAtomicMaxHandoffs(factory.create(System::currentTimeMillis), 8, 100_000);
    verifyPhaseBarrierOrdering(factory.create(System::currentTimeMillis), 8, 500, 32);
    verifyInstrumentedLinearizabilityHistory(factory.create(System::currentTimeMillis), 2, 15_000);
    verifyInstrumentedLinearizabilityHistory(factory.create(System::currentTimeMillis), 8, 10_000);
    verifyInstrumentedLinearizabilityHistory(factory.create(System::currentTimeMillis), 16, 4_000);
    verifyConcurrentClockChaos(factory, 8, 40_000);
  }

  /** Races 8 threads on brand-new generator instances to verify concurrent first initialization. */
  private static void verifyConcurrentFirstInitialization(UuidV7Factory factory) {
    for (int trial = 0; trial < 50; trial++) {
      UuidV7Generator freshGen = factory.create(System::currentTimeMillis);
      UUID[] firstIds = new UUID[8];
      runParallel(
          8,
          tid -> {
            UUID id = generateMixed(freshGen, tid, new byte[48]);
            StructureSuite.assertValidV7(id, "first-init tid=" + tid);
            firstIds[tid] = id;
          });
      Arrays.sort(firstIds, UuidV7Order::compareUnsigned);
      for (int i = 1; i < firstIds.length; i++) {
        if (UuidV7Order.compareUnsigned(firstIds[i], firstIds[i - 1]) == 0) {
          throw new VerificationFailure(
              "Duplicate UUID during concurrent first-call initialization: " + firstIds[i]);
        }
      }
    }
  }

  /** Verifies zero collisions, valid layout, and strict per-thread monotonicity across 800k IDs. */
  private static void verifyConcurrentUniquenessAndPerThreadOrder(
      UuidV7Generator gen, int threads, int idsPerThread) {
    int total = threads * idsPerThread;
    UUID[] all = new UUID[total];

    runParallel(
        threads,
        tid -> {
          int base = tid * idsPerThread;
          byte[] buf = new byte[48];
          UUID prev = null;
          for (int i = 0; i < idsPerThread; i++) {
            UUID id = generateMixed(gen, i + tid, buf);
            StructureSuite.assertValidV7(id, "concurrent-unique t=" + tid + " #" + i);
            if (prev != null && UuidV7Order.compareUnsigned(id, prev) <= 0) {
              throw new VerificationFailure(
                  "Per-thread monotonicity violated on thread "
                      + tid
                      + " at #"
                      + i
                      + ": "
                      + prev
                      + " -> "
                      + id);
            }
            prev = id;
            all[base + i] = id;
          }
        });

    Arrays.parallelSort(all, UuidV7Order::compareUnsigned);
    for (int i = 1; i < total; i++) {
      if (UuidV7Order.compareUnsigned(all[i], all[i - 1]) == 0) {
        throw new VerificationFailure("Duplicate UUID generated under concurrency: " + all[i]);
      }
    }
  }

  /**
   * Real-time happens-before handoff probe with monotonic unsigned atomic-max publication (never
   * regresses the published watermark).
   */
  private static void verifyAtomicMaxHandoffs(
      UuidV7Generator gen, int threads, int itersPerThread) {
    AtomicReference<UUID> maxCompleted = new AtomicReference<>(gen.next());
    AtomicReference<String> violation = new AtomicReference<>(null);

    runParallel(
        threads,
        tid -> {
          byte[] buf = new byte[48];
          UUID prevLocal = null;
          for (int i = 0; i < itersPerThread; i++) {
            if (violation.get() != null) {
              return;
            }
            UUID observed = maxCompleted.get(); // acquire: observed ALREADY completed
            UUID fresh = generateMixed(gen, i + tid, buf);
            StructureSuite.assertValidV7(fresh, "handoff t=" + tid + " #" + i);

            if (UuidV7Order.compareUnsigned(fresh, observed) <= 0) {
              violation.compareAndSet(
                  null,
                  "Real-time linearizability violation on thread "
                      + tid
                      + " iter "
                      + i
                      + ": observed completed UUID "
                      + observed
                      + " BEFORE invoking generator, but received smaller/equal UUID "
                      + fresh);
              return;
            }
            if (prevLocal != null && UuidV7Order.compareUnsigned(fresh, prevLocal) <= 0) {
              violation.compareAndSet(
                  null, "Per-thread ordering violation during handoff: " + prevLocal + " -> " + fresh);
              return;
            }
            prevLocal = fresh;
            publishUnsignedMax(maxCompleted, fresh);
          }
        });

    if (violation.get() != null) {
      throw new VerificationFailure(violation.get());
    }
  }

  /**
   * Barrier-synchronized phase check: every UUID generated in phase P+1 MUST strictly exceed the
   * maximum UUID completed across all threads in phase P.
   */
  private static void verifyPhaseBarrierOrdering(
      UuidV7Generator gen, int threads, int phases, int callsPerPhase) {
    CyclicBarrier barrier = new CyclicBarrier(threads);
    UUID[][] phaseMax = new UUID[phases][threads];
    UUID[][] phaseMin = new UUID[phases][threads];

    runParallel(
        threads,
        tid -> {
          byte[] buf = new byte[48];
          for (int p = 0; p < phases; p++) {
            UUID min = null;
            UUID max = null;
            for (int c = 0; c < callsPerPhase; c++) {
              UUID id = generateMixed(gen, p + c + tid, buf);
              StructureSuite.assertValidV7(id, "phase p=" + p + " t=" + tid);
              if (min == null || UuidV7Order.compareUnsigned(id, min) < 0) {
                min = id;
              }
              if (max == null || UuidV7Order.compareUnsigned(id, max) > 0) {
                max = id;
              }
            }
            phaseMin[p][tid] = min;
            phaseMax[p][tid] = max;
            try {
              barrier.await(WORKER_TIMEOUT_SECONDS, TimeUnit.SECONDS);
            } catch (Exception e) {
              throw new VerificationFailure("Phase barrier failed: " + e);
            }
          }
        });

    for (int p = 1; p < phases; p++) {
      UUID prevMax = phaseMax[p - 1][0];
      for (int t = 1; t < threads; t++) {
        if (UuidV7Order.compareUnsigned(phaseMax[p - 1][t], prevMax) > 0) {
          prevMax = phaseMax[p - 1][t];
        }
      }
      for (int t = 0; t < threads; t++) {
        if (UuidV7Order.compareUnsigned(phaseMin[p][t], prevMax) <= 0) {
          throw new VerificationFailure(
              "Phase-barrier real-time linearizability violation between phase "
                  + (p - 1)
                  + " max "
                  + prevMax
                  + " and phase "
                  + p
                  + " thread "
                  + t
                  + " min "
                  + phaseMin[p][t]);
        }
      }
    }
  }

  /**
   * Exact instrumented invocation/response history checker for monotonic unique generators.
   *
   * <p>Records each operation's global invocation event sequence and completion event sequence,
   * replays the trace in event order, and verifies EVERY real-time precedence edge {@code
   * resp(A) < inv(B) => UUID(A) < UUID(B)} plus global uniqueness across all operations.
   */
  private static void verifyInstrumentedLinearizabilityHistory(
      UuidV7Generator gen, int threads, int opsPerThread) {
    int totalOps = threads * opsPerThread;
    AtomicLong eventClock = new AtomicLong(0);
    int[] invSeq = new int[totalOps];
    int[] respSeq = new int[totalOps];
    UUID[] results = new UUID[totalOps];

    runParallel(
        threads,
        tid -> {
          int base = tid * opsPerThread;
          byte[] buf = new byte[48];
          SplittableRandom rng = new SplittableRandom(0x5A11_1000L + tid);
          for (int i = 0; i < opsPerThread; i++) {
            int opId = base + i;
            int inv = (int) eventClock.getAndIncrement();
            UUID id = generateMixed(gen, rng.nextInt(), buf);
            int resp = (int) eventClock.getAndIncrement();
            StructureSuite.assertValidV7(id, "history t=" + tid + " #" + i);
            invSeq[opId] = inv;
            respSeq[opId] = resp;
            results[opId] = id;
          }
        });

    // Event array: encoded as (opId << 1) | isResponse (0 = inv, 1 = resp)
    int[] events = new int[totalOps * 2];
    for (int op = 0; op < totalOps; op++) {
      events[invSeq[op]] = op << 1;
      events[respSeq[op]] = (op << 1) | 1;
    }

    // Replay in strict event order: track greatest UUID completed so far
    UUID[] invLowerBound = new UUID[totalOps];
    UUID maxCompletedSoFar = null;

    for (int ev : events) {
      int op = ev >>> 1;
      boolean isResp = (ev & 1) == 1;
      if (!isResp) {
        invLowerBound[op] = maxCompletedSoFar;
      } else {
        UUID ret = results[op];
        UUID lb = invLowerBound[op];
        if (lb != null && UuidV7Order.compareUnsigned(ret, lb) <= 0) {
          throw new VerificationFailure(
              "Instrumented history linearizability violation (threads="
                  + threads
                  + "): op completed with "
                  + ret
                  + " <= already-completed predecessor "
                  + lb);
        }
        if (maxCompletedSoFar == null || UuidV7Order.compareUnsigned(ret, maxCompletedSoFar) > 0) {
          maxCompletedSoFar = ret;
        }
      }
    }

    // Also verify global uniqueness across the entire history
    UUID[] sorted = results.clone();
    Arrays.parallelSort(sorted, UuidV7Order::compareUnsigned);
    for (int i = 1; i < sorted.length; i++) {
      if (UuidV7Order.compareUnsigned(sorted[i], sorted[i - 1]) == 0) {
        throw new VerificationFailure("Duplicate UUID in instrumented history: " + sorted[i]);
      }
    }
  }

  /** Combines 8 workers (both APIs) with an adversarial clock thread stepping backward & forward. */
  private static void verifyConcurrentClockChaos(
      UuidV7Factory factory, int threads, int itersPerThread) {
    long base = 1_780_000_000_000L;
    AtomicLong chaosClock = new AtomicLong(base);
    UuidV7Generator gen = factory.create(chaosClock::get);

    AtomicBoolean stopChaos = new AtomicBoolean(false);
    AtomicReference<UUID> maxCompleted = new AtomicReference<>(gen.next());
    AtomicReference<String> violation = new AtomicReference<>(null);

    Thread clockThread =
        Thread.ofPlatform()
            .name("clock-chaos")
            .start(
                () -> {
                  long s = 0x1234_5678_9ABC_DEF0L;
                  int step = 0;
                  while (!stopChaos.get()) {
                    s ^= (s << 13);
                    s ^= (s >>> 7);
                    s ^= (s << 17);
                    long t;
                    int mode = step++ & 7;
                    if (mode == 0) {
                      t = base - 500;
                    } else if (mode == 1) {
                      t = -1_000L;
                    } else if (mode == 2) {
                      t = base + (step >>> 4);
                    } else {
                      t = base + Math.floorMod(s, 50L) - 25L;
                    }
                    chaosClock.set(t);
                    Thread.onSpinWait();
                  }
                });

    try {
      int total = threads * itersPerThread;
      UUID[] all = new UUID[total];

      runParallel(
          threads,
          tid -> {
            int offset = tid * itersPerThread;
            byte[] buf = new byte[48];
            for (int i = 0; i < itersPerThread; i++) {
              UUID observed = maxCompleted.get();
              UUID fresh = generateMixed(gen, i + tid, buf);
              StructureSuite.assertValidV7(fresh, "concurrent-chaos t=" + tid + " #" + i);
              if (UuidV7Order.compareUnsigned(fresh, observed) <= 0) {
                violation.compareAndSet(
                    null,
                    "Linearizability violation under concurrent clock chaos: "
                        + observed
                        + " -> "
                        + fresh);
              }
              publishUnsignedMax(maxCompleted, fresh);
              all[offset + i] = fresh;
            }
          });

      if (violation.get() != null) {
        throw new VerificationFailure(violation.get());
      }

      Arrays.parallelSort(all, UuidV7Order::compareUnsigned);
      for (int i = 1; i < total; i++) {
        if (UuidV7Order.compareUnsigned(all[i], all[i - 1]) == 0) {
          throw new VerificationFailure(
              "Duplicate UUID under concurrent clock chaos: " + all[i]);
        }
      }
    } finally {
      stopChaos.set(true);
      try {
        clockThread.join(2_000);
      } catch (InterruptedException e) {
        Thread.currentThread().interrupt();
      }
    }
  }

  private static UUID generateMixed(UuidV7Generator gen, int selector, byte[] buf) {
    if ((selector & 1) == 0) {
      return gen.next();
    }
    int offset = Math.floorMod(selector, buf.length - UuidV7Generator.ASCII_LENGTH + 1);
    gen.nextAscii(buf, offset);
    return UuidV7Order.parseStrictLowercaseAscii(buf, offset);
  }

  private static void publishUnsignedMax(AtomicReference<UUID> ref, UUID candidate) {
    ref.accumulateAndGet(
        candidate, (cur, upd) -> UuidV7Order.compareUnsigned(upd, cur) > 0 ? upd : cur);
  }

  @FunctionalInterface
  private interface WorkerTask {
    void run(int threadId);
  }

  private static void runParallel(int threads, WorkerTask task) {
    ExecutorService pool = Executors.newFixedThreadPool(threads);
    CountDownLatch ready = new CountDownLatch(threads);
    CountDownLatch go = new CountDownLatch(1);
    List<Future<Void>> futures = new ArrayList<>(threads);
    try {
      for (int t = 0; t < threads; t++) {
        final int tid = t;
        Callable<Void> callable =
            () -> {
              ready.countDown();
              go.await();
              task.run(tid);
              return null;
            };
        futures.add(pool.submit(callable));
      }
      if (!ready.await(WORKER_TIMEOUT_SECONDS, TimeUnit.SECONDS)) {
        throw new VerificationFailure("Workers failed to become ready in time");
      }
      go.countDown();
      for (Future<Void> f : futures) {
        f.get(WORKER_TIMEOUT_SECONDS, TimeUnit.SECONDS);
      }
    } catch (TimeoutException e) {
      throw new VerificationFailure(
          "Concurrent verification timed out after " + WORKER_TIMEOUT_SECONDS + "s (possible deadlock/livelock)");
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new VerificationFailure("Verification interrupted");
    } catch (ExecutionException e) {
      Throwable cause = e.getCause();
      if (cause instanceof VerificationFailure vf) {
        throw vf;
      }
      if (cause instanceof RuntimeException re) {
        throw re;
      }
      throw new VerificationFailure("Concurrent worker threw: " + cause);
    } finally {
      pool.shutdownNow();
    }
  }
}
