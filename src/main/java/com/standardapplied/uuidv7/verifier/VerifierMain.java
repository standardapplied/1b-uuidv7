/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7.verifier;

import java.nio.file.Files;
import java.nio.file.Path;
import java.security.SecureRandom;
import java.util.HexFormat;
import java.util.List;
import java.util.concurrent.TimeUnit;

/**
 * Parent judge CLI for the 1B-UUIDv7 verification gauntlet.
 *
 * <p>Executes strict manifest validation and Java 25 {@code ClassFile} bytecode allowlist auditing
 * <em>before</em> loading any submission class, then runs Layers 1–5 inside an isolated child JVM
 * with a hard timeout and a parent-verified 128-bit nonce receipt (preventing forged passes via
 * {@code Runtime.halt(0)} or {@code System.exit(0)}).
 */
public final class VerifierMain {

  private static final long CHILD_TIMEOUT_SECONDS = 120L;

  private VerifierMain() {}

  public static void main(String[] args) throws Exception {
    Path repoRoot = Path.of("").toAbsolutePath();
    List<String> slugs = args.length > 0 ? List.of(args) : EntryLoader.listSlugs(repoRoot);

    if (slugs.isEmpty()) {
      System.err.println("No entries found under entries/");
      System.exit(1);
    }

    boolean allPassed = true;
    for (String slug : slugs) {
      if (!verifyEntry(repoRoot, slug)) {
        allPassed = false;
      }
    }

    if (!allPassed) {
      System.exit(1);
    }
  }

  private static boolean verifyEntry(Path repoRoot, String slug) {
    System.out.println("========================================================================");
    System.out.println("1B-UUIDv7 VERIFICATION GAUNTLET: " + slug);
    System.out.println("========================================================================");

    Path receiptFile = null;
    try {
      // Phase A: Parent-only manifest validation + bytecode allowlist audit (ZERO submission code loaded)
      EntryLoader.EntryMetadata meta = EntryLoader.loadMetadata(repoRoot, slug);
      System.out.printf(
          "  Entry:  %s (%s) | mode=%s | csprng=%s%n",
          meta.name(), meta.author(), meta.mode(), meta.csprng());

      Path classesRoot = repoRoot.resolve("target/classes");
      long t0 = System.nanoTime();
      BytecodeAuditor.AuditResult audit =
          BytecodeAuditor.auditEntry(classesRoot, slug, meta.factoryClass());
      double s0 = (System.nanoTime() - t0) / 1e9;
      System.out.printf(
          "  [PASS] Layer 0: Manifest & Bytecode Allowlist Audit (%.2fs) — %d class(es), sha256=%s%n",
          s0, audit.classCount(), audit.sha256Digest().substring(0, 16));

      // Phase B: Isolated child JVM executing Layers 1–5 with nonce-authenticated receipt
      byte[] nonceBytes = new byte[16];
      new SecureRandom().nextBytes(nonceBytes);
      String nonce = HexFormat.of().formatHex(nonceBytes);
      receiptFile = Files.createTempFile("1b-uuidv7-verify-", ".receipt");

      String javaBin = Path.of(System.getProperty("java.home"), "bin", "java").toString();
      ProcessBuilder pb =
          new ProcessBuilder(
              javaBin,
              "--add-modules",
              "jdk.incubator.vector",
              "-Xmx1g",
              "-cp",
              classesRoot.toString(),
              VerifierWorker.class.getName(),
              slug);
      pb.directory(repoRoot.toFile());
      pb.redirectOutput(ProcessBuilder.Redirect.INHERIT);
      pb.redirectError(ProcessBuilder.Redirect.INHERIT);

      Process proc = pb.start();
      // Pass nonce & receipt path over stdin (never in argv / sun.java.command)
      try (var os = proc.getOutputStream()) {
        os.write((nonce + "\n" + receiptFile + "\n").getBytes(java.nio.charset.StandardCharsets.UTF_8));
        os.flush();
      }
      boolean finished = proc.waitFor(CHILD_TIMEOUT_SECONDS, TimeUnit.SECONDS);
      if (!finished) {
        proc.destroyForcibly();
        throw new VerificationFailure(
            "Child verifier timed out after " + CHILD_TIMEOUT_SECONDS + "s");
      }
      int exitCode = proc.exitValue();
      if (exitCode != 0) {
        throw new VerificationFailure("Child verifier exited with code " + exitCode);
      }

      String receipt = Files.readString(receiptFile);
      String expected =
          "STATUS=PASS\n"
              + "SLUG="
              + slug
              + "\n"
              + "DIGEST="
              + audit.sha256Digest()
              + "\n"
              + "NONCE="
              + nonce
              + "\n";
      if (!expected.equals(receipt)) {
        throw new VerificationFailure(
            "Invalid or missing verification receipt (possible early exit / Runtime.halt attempt)");
      }

      if (meta.formalProof() != null) {
        System.out.println(
            "  [INFO] Optional Formal Evidence: declared at "
                + meta.formalProof()
                + " (checked via ./verify-formal.sh)");
      } else {
        System.out.println("  [INFO] Optional Formal Evidence: none declared");
      }

      System.out.println(
          "RESULT: PASS (" + slug + ", sha256=" + audit.sha256Digest().substring(0, 16) + ")");
      return true;
    } catch (Throwable t) {
      System.err.println("  [FAIL] " + t.getMessage());
      if (!(t instanceof VerificationFailure)) {
        t.printStackTrace(System.err);
      }
      System.err.println("RESULT: FAIL (" + slug + ")");
      return false;
    } finally {
      if (receiptFile != null) {
        try {
          Files.deleteIfExists(receiptFile);
        } catch (Exception ignored) {
        }
      }
    }
  }
}
