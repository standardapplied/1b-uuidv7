/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.bench;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.api.UuidV7Order;
import com.standardapplied.uuidv7.verifier.BytecodeAuditor;
import com.standardapplied.uuidv7.verifier.DriftSuite;
import com.standardapplied.uuidv7.verifier.EntryLoader;
import com.standardapplied.uuidv7.verifier.VerificationFailure;
import java.io.IOException;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.lang.management.GarbageCollectorMXBean;
import java.lang.management.ManagementFactory;
import java.nio.ByteOrder;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.SecureRandom;
import java.time.Instant;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.SplittableRandom;
import java.util.UUID;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;
import java.util.concurrent.atomic.AtomicReference;

/**
 * Reproducible benchmark harness for 1B-UUIDv7 with embedded randomized correctness validation.
 *
 * <p>Key methodology properties:
 *
 * <ul>
 *   <li>Runs {@link BytecodeAuditor} before loading any submission class and binds results to the
 *       exact bytecode SHA-256 digest.
 *   <li>Uses the exact same {@link UuidV7Factory#create(java.util.function.LongSupplier)} SPI as
 *       the verifier ({@code System::currentTimeMillis}).
 *   <li>Consumes all 36 bytes of {@code nextAscii()} output on every hot-loop iteration via
 *       little-endian {@link VarHandle} bulk loads to prevent dead-store elimination.
 *   <li>Performs unpredictable randomized in-bench validation (~1 in 256 calls): checks RFC 9562
 *       version/variant, strict lowercase ASCII parsing, per-thread monotonicity, and enforced
 *       bracketed drift {@code [wallBefore - 1 ms, wallAfter + 50 ms]}. Any violation fails the
 *       benchmark run immediately.
 *   <li>Warms up the same generator instance and thread pool before measuring steady-state rounds,
 *       records constructor latency separately, reports GC stats and exact latency sample counts,
 *       and prevents custom runs from masquerading as official {@code --1b} presets.
 * </ul>
 */
public final class BenchMain {

  public static volatile long BLACKHOLE = 0L;

  private static final VarHandle LE_LONG =
      MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
  private static final VarHandle LE_INT =
      MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
  private static final SecureRandom SAMPLE_SEED_RNG = new SecureRandom();
  private static final long ROUND_TIMEOUT_SECONDS = 900L;

  public record RunMeasurement(
      double seconds,
      double millionPerSec,
      double aggNsPerId,
      long p50Ns,
      long p99Ns,
      long p999Ns,
      long latencySamples,
      long minDriftMs,
      long maxDriftMs,
      long gcCount,
      long gcTimeMs) {}

  public record BenchmarkSummary(
      String workload,
      int threads,
      long totalIds,
      int warmupRounds,
      int measuredRounds,
      double createMs,
      double medianSeconds,
      double minSeconds,
      double maxSeconds,
      double medianMillionPerSec,
      double medianAggNsPerId,
      long medianP50Ns,
      long medianP99Ns,
      long medianP999Ns,
      long medianSamples,
      long minDriftMs,
      long maxDriftMs,
      long totalGcCount,
      long totalGcTimeMs,
      double[] rawSeconds) {}

  private BenchMain() {}

  public static void main(String[] args) throws Exception {
    String slug = null;
    String preset = null;
    Long customCount = null;
    Integer customThreads = null;
    Integer customRounds = null;

    for (int i = 0; i < args.length; i++) {
      switch (args[i]) {
        case "--quick", "--standard", "--1b" -> {
          if (preset != null) {
            throw new IllegalArgumentException(
                "Conflicting preset flags: " + preset + " and " + args[i]);
          }
          preset = args[i].substring(2);
        }
        case "--count" -> {
          if (i + 1 >= args.length) {
            throw new IllegalArgumentException("--count requires a value");
          }
          customCount = Long.parseLong(args[++i]);
        }
        case "--threads" -> {
          if (i + 1 >= args.length) {
            throw new IllegalArgumentException("--threads requires a value");
          }
          customThreads = Integer.parseInt(args[++i]);
        }
        case "--rounds" -> {
          if (i + 1 >= args.length) {
            throw new IllegalArgumentException("--rounds requires a value");
          }
          customRounds = Integer.parseInt(args[++i]);
        }
        default -> {
          if (args[i].startsWith("--")) {
            throw new IllegalArgumentException("Unknown flag: " + args[i]);
          }
          if (slug != null) {
            throw new IllegalArgumentException(
                "Multiple entry arguments disallowed (got '" + slug + "' and '" + args[i] + "')");
          }
          slug = args[i];
        }
      }
    }

    if (slug == null) {
      slug = "baseline";
    }
    if (preset == null) {
      preset = (customCount != null || customThreads != null || customRounds != null)
          ? "custom"
          : "standard";
    }

    if ("1b".equals(preset)
        && (customCount != null || customThreads != null || customRounds != null)) {
      throw new IllegalArgumentException(
          "Official --1b preset is immutable (cannot override --count, --threads, or --rounds). Use custom flags without --1b.");
    }

    long count;
    int threads;
    int warmupRounds;
    int measuredRounds;
    boolean headline1B = "1b".equals(preset);

    switch (preset) {
      case "quick" -> {
        count = customCount != null ? customCount : 2_000_000L;
        threads =
            customThreads != null
                ? customThreads
                : Math.max(2, Math.min(8, Runtime.getRuntime().availableProcessors()));
        warmupRounds = 1;
        measuredRounds = customRounds != null ? customRounds : 3;
        if (customCount != null || customThreads != null || customRounds != null) {
          preset = "custom";
        }
      }
      case "standard" -> {
        count = customCount != null ? customCount : 10_000_000L;
        threads = customThreads != null ? customThreads : 8;
        warmupRounds = 2;
        measuredRounds = customRounds != null ? customRounds : 5;
        if (customCount != null || customThreads != null || customRounds != null) {
          preset = "custom";
        }
      }
      case "1b" -> {
        count = 1_000_000_000L;
        threads = 8;
        warmupRounds = 1;
        measuredRounds = 3;
      }
      case "custom" -> {
        count = customCount != null ? customCount : 10_000_000L;
        threads =
            customThreads != null
                ? customThreads
                : Math.max(2, Math.min(8, Runtime.getRuntime().availableProcessors()));
        warmupRounds = 1;
        measuredRounds = customRounds != null ? customRounds : 3;
      }
      default -> throw new IllegalArgumentException("Unknown preset: " + preset);
    }

    if (count < 10_000L) {
      throw new IllegalArgumentException("--count must be >= 10,000, got " + count);
    }
    if (threads < 1 || threads > 256) {
      throw new IllegalArgumentException("--threads must be in [1, 256], got " + threads);
    }
    if (measuredRounds < 1 || measuredRounds > 100) {
      throw new IllegalArgumentException("--rounds must be in [1, 100], got " + measuredRounds);
    }

    Path repoRoot = Path.of("").toAbsolutePath();
    EntryLoader.EntryMetadata meta = EntryLoader.loadMetadata(repoRoot, slug);
    BytecodeAuditor.AuditResult audit =
        BytecodeAuditor.auditEntry(repoRoot.resolve("target/classes"), slug, meta.factoryClass());
    UuidV7Factory factory = EntryLoader.instantiate(meta);

    String cpuModel = readCpuModel();
    String gitCommit = readGitCommit(repoRoot);
    List<String> jvmArgs = ManagementFactory.getRuntimeMXBean().getInputArguments();

    System.out.println("========================================================================");
    System.out.printf("1B-UUIDv7 BENCHMARK: %s (%s) [preset=%s]%n", meta.name(), meta.author(), preset);
    System.out.printf(
        "  Artifact: sha256=%s (%d classes) | Commit: %s%n",
        audit.sha256Digest().substring(0, 16), audit.classCount(), gitCommit);
    System.out.printf(
        "  JVM: %s (%s) | CPUs: %d (%s)%n",
        System.getProperty("java.version"),
        System.getProperty("java.vm.name"),
        Runtime.getRuntime().availableProcessors(),
        cpuModel);
    System.out.printf(
        "  Threads: %d | Count: %,d | Rounds: %d (warmup %d)%n",
        threads, count, measuredRounds, warmupRounds);
    System.out.println("========================================================================");

    List<BenchmarkSummary> summaries = new ArrayList<>();
    if (headline1B) {
      summaries.add(
          benchmark("next_1b", factory, false, threads, count, warmupRounds, measuredRounds));
      summaries.add(
          benchmark("nextAscii_1b", factory, true, threads, count, warmupRounds, measuredRounds));
    } else {
      summaries.add(benchmark("next_1t", factory, false, 1, count, warmupRounds, measuredRounds));
      summaries.add(
          benchmark("next_" + threads + "t", factory, false, threads, count, warmupRounds, measuredRounds));
      summaries.add(
          benchmark("nextAscii_1t", factory, true, 1, count, warmupRounds, measuredRounds));
      summaries.add(
          benchmark("nextAscii_" + threads + "t", factory, true, threads, count, warmupRounds, measuredRounds));
    }

    printTable(summaries);
    Path outFile = repoRoot.resolve("results").resolve(slug + "-" + preset + ".json");
    writeJson(outFile, meta, audit, preset, gitCommit, cpuModel, jvmArgs, threads, count, summaries);
    System.out.println("\nWrote results to " + outFile);
  }

  private static BenchmarkSummary benchmark(
      String workload,
      UuidV7Factory factory,
      boolean asciiMode,
      int threads,
      long totalIds,
      int warmupRounds,
      int measuredRounds) {
    // Measure generator creation separately
    long c0 = System.nanoTime();
    UuidV7Generator gen = factory.create(System::currentTimeMillis);
    double createMs = (System.nanoTime() - c0) / 1e6;

    // Keep ONE warm daemon thread pool + ONE generator instance across warmup and measured rounds
    // (daemon workers ensure the JVM exits immediately if a hanging entry triggers timeout)
    ExecutorService pool =
        Executors.newFixedThreadPool(
            threads,
            r -> {
              Thread t = new Thread(r, "bench-worker");
              t.setDaemon(true);
              return t;
            });
    try {
      long warmupCount = Math.min(totalIds, 1_000_000L);
      for (int w = 0; w < warmupRounds; w++) {
        runOnce(pool, gen, asciiMode, threads, warmupCount);
      }

      RunMeasurement[] runs = new RunMeasurement[measuredRounds];
      for (int r = 0; r < measuredRounds; r++) {
        runs[r] = runOnce(pool, gen, asciiMode, threads, totalIds);
      }

      double[] rawSecs = Arrays.stream(runs).mapToDouble(RunMeasurement::seconds).toArray();
      double[] sortedSecs = rawSecs.clone();
      Arrays.sort(sortedSecs);
      double medSec = median(sortedSecs);
      double medMps = (totalIds / 1e6) / medSec;
      double medAggNs = (medSec * 1e9) / totalIds;

      long[] p50s = Arrays.stream(runs).mapToLong(RunMeasurement::p50Ns).sorted().toArray();
      long[] p99s = Arrays.stream(runs).mapToLong(RunMeasurement::p99Ns).sorted().toArray();
      long[] p999s = Arrays.stream(runs).mapToLong(RunMeasurement::p999Ns).sorted().toArray();
      long[] samps =
          Arrays.stream(runs).mapToLong(RunMeasurement::latencySamples).sorted().toArray();
      long minDrift = Arrays.stream(runs).mapToLong(RunMeasurement::minDriftMs).min().orElse(0L);
      long maxDrift = Arrays.stream(runs).mapToLong(RunMeasurement::maxDriftMs).max().orElse(0L);
      long totalGcCount = Arrays.stream(runs).mapToLong(RunMeasurement::gcCount).sum();
      long totalGcTime = Arrays.stream(runs).mapToLong(RunMeasurement::gcTimeMs).sum();

      return new BenchmarkSummary(
          workload,
          threads,
          totalIds,
          warmupRounds,
          measuredRounds,
          createMs,
          medSec,
          sortedSecs[0],
          sortedSecs[sortedSecs.length - 1],
          medMps,
          medAggNs,
          medianLong(p50s),
          medianLong(p99s),
          medianLong(p999s),
          medianLong(samps),
          minDrift,
          maxDrift,
          totalGcCount,
          totalGcTime,
          rawSecs);
    } finally {
      pool.shutdownNow();
    }
  }

  private static RunMeasurement runOnce(
      ExecutorService pool,
      UuidV7Generator gen,
      boolean asciiMode,
      int threads,
      long totalIds) {
    long basePerThread = totalIds / threads;
    long remainder = totalIds % threads;

    CountDownLatch ready = new CountDownLatch(threads);
    CountDownLatch go = new CountDownLatch(1);
    AtomicReference<String> violation = new AtomicReference<>(null);
    List<Future<WorkerResult>> futures = new ArrayList<>(threads);

    long roundBaseSeed = SAMPLE_SEED_RNG.nextLong();
    long[] gcBefore = snapshotGc();

    try {
      for (int t = 0; t < threads; t++) {
        final int tid = t;
        final long myCount = basePerThread + (t < remainder ? 1 : 0);
        final long workerSeed = roundBaseSeed ^ ((long) (tid + 1) * 0x9E37_79B9_7F4A_7C15L);
        futures.add(
            pool.submit(
                () -> {
                  // Pre-allocate per-thread scratch outside the timed window
                  LatencyHistogram hist = new LatencyHistogram();
                  byte[] buf = asciiMode ? new byte[UuidV7Generator.ASCII_LENGTH] : null;
                  SplittableRandom rng = new SplittableRandom(workerSeed);
                  ready.countDown();
                  go.await();
                  WorkerResult res =
                      asciiMode
                          ? runAsciiWorker(gen, myCount, buf, hist, rng, violation)
                          : runUuidWorker(gen, myCount, hist, rng, violation);
                  return res;
                }));
      }

      if (!ready.await(30, TimeUnit.SECONDS)) {
        throw new IllegalStateException("Benchmark workers failed to become ready within 30s");
      }
      long startNs = System.nanoTime();
      long deadlineNs = startNs + TimeUnit.SECONDS.toNanos(ROUND_TIMEOUT_SECONDS);
      go.countDown();

      LatencyHistogram merged = new LatencyHistogram();
      long sink = 0L;
      long maxFinishNs = startNs;
      long minDrift = Long.MAX_VALUE;
      long maxDrift = Long.MIN_VALUE;
      for (Future<WorkerResult> f : futures) {
        long remainingNs = deadlineNs - System.nanoTime();
        if (remainingNs <= 0L) {
          throw new TimeoutException("Round deadline exceeded");
        }
        WorkerResult r = f.get(remainingNs, TimeUnit.NANOSECONDS);
        if (r.finishNs() > maxFinishNs) {
          maxFinishNs = r.finishNs();
        }
        sink ^= r.sink();
        merged.merge(r.histogram());
        if (r.minDriftMs() < minDrift) {
          minDrift = r.minDriftMs();
        }
        if (r.maxDriftMs() > maxDrift) {
          maxDrift = r.maxDriftMs();
        }
      }
      BLACKHOLE ^= sink;

      if (violation.get() != null) {
        throw new VerificationFailure("In-benchmark validation FAILED: " + violation.get());
      }

      long[] gcAfter = snapshotGc();
      long elapsedNs = Math.max(1L, maxFinishNs - startNs);
      double sec = elapsedNs / 1e9;
      double mps = (totalIds / 1e6) / sec;
      double aggNs = (double) elapsedNs / totalIds;

      return new RunMeasurement(
          sec,
          mps,
          aggNs,
          merged.percentileNs(0.50),
          merged.percentileNs(0.99),
          merged.percentileNs(0.999),
          merged.totalCount(),
          minDrift == Long.MAX_VALUE ? 0L : minDrift,
          maxDrift == Long.MIN_VALUE ? 0L : maxDrift,
          gcAfter[0] - gcBefore[0],
          gcAfter[1] - gcBefore[1]);
    } catch (TimeoutException e) {
      throw new VerificationFailure(
          "Benchmark round timed out after " + ROUND_TIMEOUT_SECONDS + "s (possible deadlock/hang)");
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new IllegalStateException("Benchmark interrupted", e);
    } catch (ExecutionException e) {
      Throwable cause = e.getCause();
      if (cause instanceof VerificationFailure vf) {
        throw vf;
      }
      throw new IllegalStateException("Benchmark worker failed", cause);
    }
  }

  private record WorkerResult(
      long sink, LatencyHistogram histogram, long minDriftMs, long maxDriftMs, long finishNs) {}

  private static WorkerResult runUuidWorker(
      UuidV7Generator gen,
      long count,
      LatencyHistogram hist,
      SplittableRandom rng,
      AtomicReference<String> violation) {
    long sink = 0L;
    long minDrift = Long.MAX_VALUE;
    long maxDrift = Long.MIN_VALUE;
    UUID prevSampled = null;
    long nextSample = rng.nextInt(1, 512);

    for (long i = 0; i < count; i++) {
      UUID id;
      if (i == nextSample) {
        long wallBefore = System.currentTimeMillis();
        long t0 = System.nanoTime();
        id = gen.next();
        long elapsed = System.nanoTime() - t0;
        long wallAfter = System.currentTimeMillis();
        hist.record(elapsed);

        if (UuidV7Order.version(id) != 7 || UuidV7Order.variantBits(id) != 2) {
          violation.compareAndSet(null, "Invalid UUIDv7 structure during benchmark: " + id);
        }
        if (prevSampled != null && UuidV7Order.compareUnsigned(id, prevSampled) <= 0) {
          violation.compareAndSet(
              null, "Per-thread monotonicity violation during benchmark: " + prevSampled + " -> " + id);
        }
        prevSampled = id;

        long ts = UuidV7Order.timestampMillis(id);
        long behind = ts - wallBefore;
        long ahead = ts - wallAfter;
        if (behind < minDrift) {
          minDrift = behind;
        }
        if (ahead > maxDrift) {
          maxDrift = ahead;
        }
        if (behind < -DriftSuite.MAX_BEHIND_MS) {
          violation.compareAndSet(
              null, "Stale timestamp during benchmark: " + behind + " ms behind wallBefore");
        }
        if (ahead > DriftSuite.MAX_AHEAD_MS) {
          violation.compareAndSet(
              null, "Timestamp runaway during benchmark: +" + ahead + " ms ahead of wallAfter");
        }
        if (violation.get() != null) {
          break;
        }
        nextSample = i + rng.nextInt(128, 385); // mean 256 -> ~39k samples on 10M
      } else {
        id = gen.next();
      }
      sink ^= id.getMostSignificantBits() ^ id.getLeastSignificantBits();
    }
    long finishNs = System.nanoTime();
    return new WorkerResult(sink, hist, minDrift, maxDrift, finishNs);
  }

  private static WorkerResult runAsciiWorker(
      UuidV7Generator gen,
      long count,
      byte[] buf,
      LatencyHistogram hist,
      SplittableRandom rng,
      AtomicReference<String> violation) {
    long sink = 0L;
    long minDrift = Long.MAX_VALUE;
    long maxDrift = Long.MIN_VALUE;
    UUID prevSampled = null;
    long nextSample = rng.nextInt(1, 512);

    for (long i = 0; i < count; i++) {
      if (i == nextSample) {
        long wallBefore = System.currentTimeMillis();
        long t0 = System.nanoTime();
        gen.nextAscii(buf, 0);
        long elapsed = System.nanoTime() - t0;
        long wallAfter = System.currentTimeMillis();
        hist.record(elapsed);

        UUID parsed;
        try {
          parsed = UuidV7Order.parseStrictLowercaseAscii(buf, 0);
        } catch (IllegalArgumentException e) {
          violation.compareAndSet(null, "Invalid ASCII output during benchmark: " + e.getMessage());
          parsed = null;
        }
        if (parsed != null) {
          if (UuidV7Order.version(parsed) != 7 || UuidV7Order.variantBits(parsed) != 2) {
            violation.compareAndSet(
                null, "Invalid ASCII UUIDv7 structure during benchmark: " + parsed);
          }
          if (prevSampled != null && UuidV7Order.compareUnsigned(parsed, prevSampled) <= 0) {
            violation.compareAndSet(
                null,
                "Per-thread ASCII monotonicity violation during benchmark: "
                    + prevSampled
                    + " -> "
                    + parsed);
          }
          prevSampled = parsed;

          long ts = UuidV7Order.timestampMillis(parsed);
          long behind = ts - wallBefore;
          long ahead = ts - wallAfter;
          if (behind < minDrift) {
            minDrift = behind;
          }
          if (ahead > maxDrift) {
            maxDrift = ahead;
          }
          if (behind < -DriftSuite.MAX_BEHIND_MS) {
            violation.compareAndSet(
                null, "Stale ASCII timestamp during benchmark: " + behind + " ms behind wallBefore");
          }
          if (ahead > DriftSuite.MAX_AHEAD_MS) {
            violation.compareAndSet(
                null,
                "ASCII timestamp runaway during benchmark: +" + ahead + " ms ahead of wallAfter");
          }
        }
        if (violation.get() != null) {
          break;
        }
        nextSample = i + rng.nextInt(128, 385);
      } else {
        gen.nextAscii(buf, 0);
      }

      // Consume ALL 36 bytes in 5 bulk loads so C2 cannot dead-store-eliminate any byte
      long w0 = (long) LE_LONG.get(buf, 0);
      long w1 = (long) LE_LONG.get(buf, 8);
      long w2 = (long) LE_LONG.get(buf, 16);
      long w3 = (long) LE_LONG.get(buf, 24);
      long w4 = Integer.toUnsignedLong((int) LE_INT.get(buf, 32));
      sink = Long.rotateLeft(sink ^ w0 ^ w1, 7) ^ w2 ^ w3 ^ w4;
    }
    long finishNs = System.nanoTime();
    return new WorkerResult(sink, hist, minDrift, maxDrift, finishNs);
  }

  private static void printTable(List<BenchmarkSummary> summaries) {
    System.out.println();
    System.out.printf(
        Locale.ROOT,
        "%-14s %3s %8s %9s %9s %9s %9s %8s %13s %6s%n",
        "Workload",
        "Thr",
        "Med (s)",
        "M UUID/s",
        "agg ns/ID",
        "p99 (ns)",
        "p99.9(ns)",
        "Samples",
        "Drift (ms)",
        "GC ms");
    System.out.println(
        "--------------------------------------------------------------------------------------------------------");
    for (BenchmarkSummary s : summaries) {
      String p999Str = s.medianSamples() >= 5_000 ? Long.toString(s.medianP999Ns()) : "n/a";
      System.out.printf(
          Locale.ROOT,
          "%-14s %3d %8.3f %9.2f %9.1f %9d %9s %8d [%+4d,%+4d] %6d%n",
          s.workload(),
          s.threads(),
          s.medianSeconds(),
          s.medianMillionPerSec(),
          s.medianAggNsPerId(),
          s.medianP99Ns(),
          p999Str,
          s.medianSamples(),
          s.minDriftMs(),
          s.maxDriftMs(),
          s.totalGcTimeMs());
    }
  }

  private static void writeJson(
      Path outFile,
      EntryLoader.EntryMetadata meta,
      BytecodeAuditor.AuditResult audit,
      String preset,
      String gitCommit,
      String cpuModel,
      List<String> jvmArgs,
      int threads,
      long count,
      List<BenchmarkSummary> summaries)
      throws IOException {
    Files.createDirectories(outFile.getParent());
    StringBuilder sb = new StringBuilder();
    sb.append("{\n");
    sb.append("  \"entry\": ").append(q(meta.slug())).append(",\n");
    sb.append("  \"name\": ").append(q(meta.name())).append(",\n");
    sb.append("  \"author\": ").append(q(meta.author())).append(",\n");
    sb.append("  \"mode\": ").append(q(meta.mode())).append(",\n");
    sb.append("  \"agent\": ").append(q(meta.agent())).append(",\n");
    sb.append("  \"model\": ").append(q(meta.model())).append(",\n");
    sb.append("  \"csprng\": ").append(q(meta.csprng())).append(",\n");
    sb.append("  \"formalProof\": ").append(q(meta.formalProof())).append(",\n");
    sb.append("  \"artifactSha256\": ").append(q(audit.sha256Digest())).append(",\n");
    sb.append("  \"artifactClasses\": ").append(audit.classCount()).append(",\n");
    sb.append("  \"preset\": ").append(q(preset)).append(",\n");
    sb.append("  \"gitCommit\": ").append(q(gitCommit)).append(",\n");
    sb.append("  \"timestampUtc\": ").append(q(Instant.now().toString())).append(",\n");
    sb.append("  \"jvm\": ").append(q(System.getProperty("java.version"))).append(",\n");
    sb.append("  \"jvmVendor\": ").append(q(System.getProperty("java.vm.vendor"))).append(",\n");
    sb.append("  \"jvmFlags\": ").append(q(String.join(" ", jvmArgs))).append(",\n");
    sb.append("  \"cpuModel\": ").append(q(cpuModel)).append(",\n");
    sb.append("  \"availableProcessors\": ")
        .append(Runtime.getRuntime().availableProcessors())
        .append(",\n");
    sb.append("  \"contendedThreads\": ").append(threads).append(",\n");
    sb.append("  \"idsPerWorkload\": ").append(count).append(",\n");
    sb.append("  \"inBenchValidationPassed\": true,\n");
    sb.append("  \"workloads\": [\n");
    for (int i = 0; i < summaries.size(); i++) {
      BenchmarkSummary s = summaries.get(i);
      sb.append(
          String.format(
              Locale.ROOT,
              "    {\"workload\": %s, \"threads\": %d, \"totalIds\": %d, \"warmupRounds\": %d,"
                  + " \"measuredRounds\": %d, \"createMs\": %.3f, \"medianSeconds\": %.6f,"
                  + " \"minSeconds\": %.6f, \"maxSeconds\": %.6f, \"medianMillionPerSec\": %.4f,"
                  + " \"medianAggNsPerId\": %.2f, \"medianP50Ns\": %d, \"medianP99Ns\": %d,"
                  + " \"medianP999Ns\": %s, \"medianLatencySamples\": %d, \"minDriftMs\": %d,"
                  + " \"maxDriftMs\": %d, \"totalGcCount\": %d, \"totalGcTimeMs\": %d,"
                  + " \"rawSeconds\": %s}%s\n",
              q(s.workload()),
              s.threads(),
              s.totalIds(),
              s.warmupRounds(),
              s.measuredRounds(),
              s.createMs(),
              s.medianSeconds(),
              s.minSeconds(),
              s.maxSeconds(),
              s.medianMillionPerSec(),
              s.medianAggNsPerId(),
              s.medianP50Ns(),
              s.medianP99Ns(),
              s.medianSamples() >= 5_000 ? Long.toString(s.medianP999Ns()) : "null",
              s.medianSamples(),
              s.minDriftMs(),
              s.maxDriftMs(),
              s.totalGcCount(),
              s.totalGcTimeMs(),
              formatDoubles(s.rawSeconds()),
              (i + 1 < summaries.size()) ? "," : ""));
    }
    sb.append("  ]\n");
    sb.append("}\n");
    Files.writeString(outFile, sb.toString());
  }

  private static double median(double[] sorted) {
    int n = sorted.length;
    if ((n & 1) == 1) {
      return sorted[n / 2];
    }
    return 0.5 * (sorted[n / 2 - 1] + sorted[n / 2]);
  }

  private static long medianLong(long[] sorted) {
    int n = sorted.length;
    if ((n & 1) == 1) {
      return sorted[n / 2];
    }
    return (sorted[n / 2 - 1] + sorted[n / 2]) / 2L;
  }

  private static long[] snapshotGc() {
    long count = 0;
    long time = 0;
    for (GarbageCollectorMXBean bean : ManagementFactory.getGarbageCollectorMXBeans()) {
      long c = bean.getCollectionCount();
      long t = bean.getCollectionTime();
      if (c > 0) {
        count += c;
      }
      if (t > 0) {
        time += t;
      }
    }
    return new long[] {count, time};
  }

  private static String readCpuModel() {
    Path cpuinfo = Path.of("/proc/cpuinfo");
    if (Files.isReadable(cpuinfo)) {
      try {
        for (String line : Files.readAllLines(cpuinfo)) {
          if (line.startsWith("model name")) {
            int colon = line.indexOf(':');
            if (colon >= 0) {
              return line.substring(colon + 1).trim();
            }
          }
        }
      } catch (IOException ignored) {
      }
    }
    return System.getProperty("os.arch");
  }

  private static String readGitCommit(Path repoRoot) {
    try {
      Process p =
          new ProcessBuilder("git", "rev-parse", "--short", "HEAD")
              .directory(repoRoot.toFile())
              .redirectErrorStream(true)
              .start();
      String out = new String(p.getInputStream().readAllBytes()).trim();
      if (p.waitFor() == 0 && !out.isEmpty()) {
        return out;
      }
    } catch (Exception ignored) {
    }
    return "uncommitted";
  }

  private static String formatDoubles(double[] arr) {
    StringBuilder sb = new StringBuilder("[");
    for (int i = 0; i < arr.length; i++) {
      if (i > 0) {
        sb.append(", ");
      }
      sb.append(String.format(Locale.ROOT, "%.6f", arr[i]));
    }
    return sb.append(']').toString();
  }

  private static String q(String s) {
    if (s == null) {
      return "null";
    }
    StringBuilder sb = new StringBuilder(s.length() + 2);
    sb.append('"');
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      switch (c) {
        case '"' -> sb.append("\\\"");
        case '\\' -> sb.append("\\\\");
        case '\b' -> sb.append("\\b");
        case '\f' -> sb.append("\\f");
        case '\n' -> sb.append("\\n");
        case '\r' -> sb.append("\\r");
        case '\t' -> sb.append("\\t");
        default -> {
          if (c < 0x20) {
            sb.append(String.format(Locale.ROOT, "\\u%04x", (int) c));
          } else {
            sb.append(c);
          }
        }
      }
    }
    sb.append('"');
    return sb.toString();
  }
}
