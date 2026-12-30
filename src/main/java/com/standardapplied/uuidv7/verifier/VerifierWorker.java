/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;

/**
 * Isolated child-JVM worker that re-audits bytecode, executes Layers 1–5, and writes a
 * nonce-authenticated verification receipt for the parent judge ({@link VerifierMain}).
 *
 * <p>Receives the verification nonce and receipt path via {@code stdin} rather than command-line
 * arguments so neither value ever appears in {@code sun.java.command} or process listings.
 */
public final class VerifierWorker {

  private VerifierWorker() {}

  public static void main(String[] args) throws Exception {
    if (args.length != 1) {
      System.err.println("Usage: VerifierWorker <slug>  (reads nonce and receiptPath from stdin)");
      System.exit(2);
    }
    String slug = args[0];

    String nonce;
    Path receiptFile;
    try (BufferedReader br =
        new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8))) {
      nonce = br.readLine();
      String receiptPathLine = br.readLine();
      if (nonce == null || nonce.isBlank() || receiptPathLine == null || receiptPathLine.isBlank()) {
        System.err.println("Missing nonce or receipt path on stdin");
        System.exit(2);
        return;
      }
      receiptFile = Path.of(receiptPathLine);
    }

    Path repoRoot = Path.of("").toAbsolutePath();
    EntryLoader.EntryMetadata meta = EntryLoader.loadMetadata(repoRoot, slug);
    // Independently recompute bytecode audit + digest inside the worker before loading classes
    BytecodeAuditor.AuditResult workerAudit =
        BytecodeAuditor.auditEntry(repoRoot.resolve("target/classes"), slug, meta.factoryClass());

    UuidV7Factory factory = EntryLoader.instantiate(meta);

    runLayer("Layer 1: RFC 9562 Structure & Format", () -> StructureSuite.verify(factory));
    runLayer("Layer 2: Adversarial Clock Chaos", () -> ClockChaosSuite.verify(factory));
    runLayer(
        "Layer 3: Concurrency & Real-Time Linearizability",
        () -> ConcurrencySuite.verify(factory));

    long t4 = System.nanoTime();
    DriftSuite.DriftReport drift = DriftSuite.verify(factory);
    double s4 = (System.nanoTime() - t4) / 1e9;
    System.out.printf(
        "  [PASS] Layer 4: Bounded Wall-Clock Drift (%.2fs) — %,d IDs (next+nextAscii), maxAhead=%+dms, minDelta=%+dms%n",
        s4, drift.generated(), drift.maxAheadMs(), drift.minDeltaMs());

    long t5 = System.nanoTime();
    RandomnessSuite.RandomnessReport rand = RandomnessSuite.verify(factory);
    double s5 = (System.nanoTime() - t5) / 1e9;
    System.out.printf(
        "  [PASS] Layer 5: Randomness Sanity Checks (%.2fs) — initH=%.2fb, maxBitZ=%.2f, chi2=%.1f, xorZ=%.2f, r1=%.4f%n",
        s5,
        rand.counterInitEntropyBits(),
        rand.maxBitZScore(),
        rand.byteChiSquared(),
        rand.maxXorBitZScore(),
        rand.lag1Autocorr());

    String receipt =
        "STATUS=PASS\n"
            + "SLUG="
            + slug
            + "\n"
            + "DIGEST="
            + workerAudit.sha256Digest()
            + "\n"
            + "NONCE="
            + nonce
            + "\n";
    Files.writeString(receiptFile, receipt, StandardCharsets.UTF_8);
  }

  private static void runLayer(String label, Runnable suite) {
    long start = System.nanoTime();
    suite.run();
    double sec = (System.nanoTime() - start) / 1e9;
    System.out.printf("  [PASS] %s (%.2fs)%n", label, sec);
  }
}
