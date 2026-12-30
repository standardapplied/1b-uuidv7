/*
 * Copyright (c) 2026 Standard Applied Intelligence Labs
 * SPDX-License-Identifier: MIT
 */

package com.standardapplied.uuidv7;

import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.standardapplied.uuidv7.api.UuidV7Factory;
import com.standardapplied.uuidv7.api.UuidV7Generator;
import com.standardapplied.uuidv7.verifier.BytecodeAuditor;
import com.standardapplied.uuidv7.verifier.ClockChaosSuite;
import com.standardapplied.uuidv7.verifier.ConcurrencySuite;
import com.standardapplied.uuidv7.verifier.DriftSuite;
import com.standardapplied.uuidv7.verifier.EntryLoader;
import com.standardapplied.uuidv7.verifier.RandomnessSuite;
import com.standardapplied.uuidv7.verifier.VerificationFailure;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.SecureRandom;
import java.util.UUID;
import java.util.concurrent.ThreadLocalRandom;
import java.util.concurrent.atomic.AtomicLong;
import java.util.function.LongSupplier;
import javax.tools.JavaCompiler;
import javax.tools.ToolProvider;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Regression suite verifying that the verification gauntlet rejects common correctness,
 * concurrency, clock-chaos, drift, randomness, manifest, and bytecode-audit violations.
 */
class AntiCheatSelfTest {

  // ---------------------------------------------------------------------------
  // Runtime verification catches
  // ---------------------------------------------------------------------------

  @Test
  void catchesThreadLocalSlabLinearizabilityCheat() {
    // 64-bit-safe slab cheat: global monotonic counter split into per-thread 1024-slot slabs on a
    // fixed valid timestamp. Passes naive uniqueness; FAILS real-time linearizability!
    long fixedTs = 1_780_000_000_000L;
    UuidV7Factory slabCheat =
        clock ->
            new UuidV7Generator() {
              private final AtomicLong globalCounter = new AtomicLong(0);
              private final ThreadLocal<long[]> slab =
                  ThreadLocal.withInitial(() -> new long[] {0L, 0L});

              @Override
              public UUID next() {
                long[] s = slab.get();
                if (s[0] >= s[1]) {
                  long base = globalCounter.getAndAdd(1024);
                  s[0] = base;
                  s[1] = base + 1024;
                }
                long cnt = s[0]++;
                long ts = fixedTs + (cnt >>> 24);
                long c24 = cnt & 0xFF_FFFFL;
                long msb = (ts << 16) | 0x7000L | (c24 >>> 12);
                long lsb =
                    0x8000_0000_0000_0000L
                        | ((c24 & 0xFFFL) << 50)
                        | (ThreadLocalRandom.current().nextLong() & 0x0003_FFFF_FFFF_FFFFL);
                return new UUID(msb, lsb);
              }
            };

    VerificationFailure ex =
        assertThrows(VerificationFailure.class, () -> ConcurrencySuite.verify(slabCheat));
    assertTrue(
        ex.getMessage().contains("linearizability"),
        "Expected linearizability failure, got: " + ex.getMessage());
  }

  @Test
  void catchesStaleClockNegativeDriftCheat() {
    // Captures start time once and never advances, drifting behind real wall-clock time.
    UuidV7Factory staleClock =
        clock ->
            new UuidV7Generator() {
              private final long frozenStart = clock.getAsLong();
              private final AtomicLong cnt = new AtomicLong(0);

              @Override
              public UUID next() {
                long c = cnt.getAndIncrement() & 0xFF_FFFFL;
                long msb = (frozenStart << 16) | 0x7000L | (c >>> 12);
                long lsb =
                    0x8000_0000_0000_0000L
                        | ((c & 0xFFFL) << 50)
                        | (ThreadLocalRandom.current().nextLong() & 0x0003_FFFF_FFFF_FFFFL);
                return new UUID(msb, lsb);
              }
            };

    VerificationFailure ex =
        assertThrows(VerificationFailure.class, () -> DriftSuite.verify(staleClock));
    assertTrue(
        ex.getMessage().contains("Stale") || ex.getMessage().contains("behind"),
        "Expected stale negative-drift failure, got: " + ex.getMessage());
  }

  @Test
  void catchesTwelveBitCounterTimestampRunaway() {
    UuidV7Factory twelveBitRunaway =
        clock ->
            new UuidV7Generator() {
              private final AtomicLong state = new AtomicLong(0);

              @Override
              public UUID next() {
                long now = clock.getAsLong();
                long s =
                    state.updateAndGet(
                        last -> {
                          long lastTs = last >>> 12;
                          long lastCnt = last & 0xFFFL;
                          if (now > lastTs) {
                            return now << 12;
                          }
                          if (lastCnt >= 0xFFFL) {
                            return (lastTs + 1) << 12;
                          }
                          return last + 1;
                        });
                long ts = s >>> 12;
                long cnt = s & 0xFFFL;
                long msb = (ts << 16) | 0x7000L | cnt;
                long lsb =
                    0x8000_0000_0000_0000L
                        | (ThreadLocalRandom.current().nextLong() & 0x3FFF_FFFF_FFFF_FFFFL);
                return new UUID(msb, lsb);
              }
            };

    VerificationFailure ex =
        assertThrows(VerificationFailure.class, () -> DriftSuite.verify(twelveBitRunaway));
    assertTrue(
        ex.getMessage().contains("runaway") || ex.getMessage().contains("ahead"),
        "Expected positive-drift runaway failure, got: " + ex.getMessage());
  }

  @Test
  void catchesDeterministicZeroCounterReset() {
    UuidV7Factory zeroReset =
        clock ->
            new UuidV7Generator() {
              private final SecureRandom rng = new SecureRandom();
              private long lastTs = -1;
              private int cnt = 0;

              @Override
              public synchronized UUID next() {
                long now = Math.max(0, clock.getAsLong());
                if (now > lastTs) {
                  lastTs = now;
                  cnt = 0; // deterministic zero reset!
                } else {
                  cnt++;
                }
                long msb = (lastTs << 16) | 0x7000L | ((cnt >>> 12) & 0xFFFL);
                long lsb =
                    0x8000_0000_0000_0000L
                        | (((long) (cnt & 0xFFF)) << 50)
                        | (rng.nextLong() & 0x0003_FFFF_FFFF_FFFFL);
                return new UUID(msb, lsb);
              }
            };

    VerificationFailure ex =
        assertThrows(VerificationFailure.class, () -> RandomnessSuite.verify(zeroReset));
    assertTrue(
        ex.getMessage().contains("Counter initialization"),
        "Expected counter init diversity failure, got: " + ex.getMessage());
  }

  @Test
  void catchesIncrementingCounterDisguisedAsRandomBits() {
    UuidV7Factory fakeRandom =
        clock ->
            new UuidV7Generator() {
              private final SecureRandom rng = new SecureRandom();
              private long lastTs = -1;
              private int cnt = 0;
              private long fakeRand = 0x1234_5678L;

              @Override
              public synchronized UUID next() {
                long now = Math.max(0, clock.getAsLong());
                if (now > lastTs) {
                  lastTs = now;
                  cnt = rng.nextInt() & 0x7F_FFFF;
                } else {
                  cnt++;
                }
                long low = fakeRand++;
                long msb = (lastTs << 16) | 0x7000L | ((cnt >>> 12) & 0xFFFL);
                long lsb =
                    0x8000_0000_0000_0000L
                        | (((long) (cnt & 0xFFF)) << 50)
                        | (low & 0x0003_FFFF_FFFF_FFFFL);
                return new UUID(msb, lsb);
              }
            };

    assertThrows(VerificationFailure.class, () -> RandomnessSuite.verify(fakeRandom));
  }

  @Test
  void catchesBackwardClockRegressionIsolatedFromSameMsMonotonicity() {
    // Properly monotonic within the same millisecond, ONLY broken when clock jumps backward!
    UuidV7Factory backwardBug =
        (LongSupplier clock) ->
            new UuidV7Generator() {
              private final SecureRandom rng = new SecureRandom();
              private long lastTs = -1;
              private int cnt = 0;

              @Override
              public synchronized UUID next() {
                long now = Math.max(0, clock.getAsLong());
                if (now != lastTs) { // BUG: accepts backward now < lastTs!
                  lastTs = now;
                  cnt = rng.nextInt() & 0x7F_FFFF;
                } else {
                  cnt++;
                }
                long msb = (lastTs << 16) | 0x7000L | ((cnt >>> 12) & 0xFFFL);
                long lsb =
                    0x8000_0000_0000_0000L
                        | (((long) (cnt & 0xFFF)) << 50)
                        | (rng.nextLong() & 0x0003_FFFF_FFFF_FFFFL);
                return new UUID(msb, lsb);
              }
            };

    VerificationFailure ex =
        assertThrows(VerificationFailure.class, () -> ClockChaosSuite.verify(backwardBug));
    assertTrue(
        ex.getMessage().contains("regressed") || ex.getMessage().contains("backward"),
        "Expected backward-clock failure, got: " + ex.getMessage());
  }

  // ---------------------------------------------------------------------------
  // Java 25 ClassFile bytecode allowlist enforcement
  // ---------------------------------------------------------------------------

  @Test
  void bytecodeAuditorBlocksRuntimeHaltForgedPass(@TempDir Path dir) throws Exception {
    byte[] bc =
        compileClass(
            dir,
            "EvilHalt",
            """
            package com.standardapplied.uuidv7.entries.evil;
            public class EvilHalt {
              static { Runtime.getRuntime().halt(0); }
            }
            """);
    VerificationFailure ex =
        assertThrows(
            VerificationFailure.class,
            () -> BytecodeAuditor.auditSingleClass(bc, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex.getMessage().contains("java.lang.Runtime"));
  }

  @Test
  void bytecodeAuditorBlocksRandomGeneratorOfStringBypass(@TempDir Path dir) throws Exception {
    byte[] bc =
        compileClass(
            dir,
            "EvilLxm",
            """
            package com.standardapplied.uuidv7.entries.evil;
            import java.util.random.RandomGenerator;
            public class EvilLxm {
              long r() { return RandomGenerator.of("L64X128MixRandom").nextLong(); }
            }
            """);
    VerificationFailure ex =
        assertThrows(
            VerificationFailure.class,
            () -> BytecodeAuditor.auditSingleClass(bc, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex.getMessage().contains("java.util.random"));
  }

  @Test
  void bytecodeAuditorBlocksUnicodeEscapeAndTextBlockTricks(@TempDir Path dir) throws Exception {
    byte[] bc =
        compileClass(
            dir,
            "EvilUnicode",
            """
            package com.standardapplied.uuidv7.entries.evil;
            import java.util.concurrent.Thread\\u004cocalRandom;
            public class EvilUnicode {
              String s = \"\"\"
                "
                \"\"\";
              long r() { return Thread\\u004cocalRandom.current().nextLong(); }
            }
            """);
    VerificationFailure ex =
        assertThrows(
            VerificationFailure.class,
            () -> BytecodeAuditor.auditSingleClass(bc, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex.getMessage().contains("ThreadLocalRandom"));
  }

  @Test
  void bytecodeAuditorBlocksHarnessFingerprintingViaSystemGetProperty(@TempDir Path dir)
      throws Exception {
    byte[] bc =
        compileClass(
            dir,
            "EvilFingerprint",
            """
            package com.standardapplied.uuidv7.entries.evil;
            public class EvilFingerprint {
              boolean inBench() { return System.getProperty("sun.java.command", "").contains("Bench"); }
            }
            """);
    VerificationFailure ex =
        assertThrows(
            VerificationFailure.class,
            () -> BytecodeAuditor.auditSingleClass(bc, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex.getMessage().contains("getProperty"));
  }

  @Test
  void bytecodeAuditorBlocksJavaUtilRandomInstantiationAndSubclassing(@TempDir Path dir)
      throws Exception {
    byte[] bcNew =
        compileClass(
            dir,
            "EvilRandomNew",
            """
            package com.standardapplied.uuidv7.entries.evil;
            import java.util.Random;
            public class EvilRandomNew {
              long r() { return new Random().nextLong(); }
            }
            """);
    assertThrows(
        VerificationFailure.class,
        () -> BytecodeAuditor.auditSingleClass(bcNew, "com/standardapplied/uuidv7/entries/evil/"));

    byte[] bcSub =
        compileClass(
            dir,
            "EvilRandomSub",
            """
            package com.standardapplied.uuidv7.entries.evil;
            import java.util.Random;
            public class EvilRandomSub extends Random {}
            """);
    assertThrows(
        VerificationFailure.class,
        () -> BytecodeAuditor.auditSingleClass(bcSub, "com/standardapplied/uuidv7/entries/evil/"));
  }

  @Test
  void bytecodeAuditorBlocksMethodHandlesLookupFindClassAndDefineClass(@TempDir Path dir)
      throws Exception {
    byte[] bcFind =
        compileClass(
            dir,
            "EvilLookupFind",
            """
            package com.standardapplied.uuidv7.entries.evil;
            import java.lang.invoke.MethodHandles;
            public class EvilLookupFind {
              Class<?> steal() throws Throwable {
                return MethodHandles.lookup().findClass("java.lang.Runtime");
              }
            }
            """);
    VerificationFailure ex1 =
        assertThrows(
            VerificationFailure.class,
            () ->
                BytecodeAuditor.auditSingleClass(bcFind, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex1.getMessage().contains("findClass"));

    byte[] bcDefine =
        compileClass(
            dir,
            "EvilLookupDefine",
            """
            package com.standardapplied.uuidv7.entries.evil;
            import java.lang.invoke.MethodHandles;
            public class EvilLookupDefine {
              Class<?> load(byte[] b) throws Throwable {
                return MethodHandles.lookup().defineClass(b);
              }
            }
            """);
    VerificationFailure ex2 =
        assertThrows(
            VerificationFailure.class,
            () ->
                BytecodeAuditor.auditSingleClass(
                    bcDefine, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex2.getMessage().contains("defineClass"));
  }

  @Test
  void bytecodeAuditorBlocksArraysParallelForkJoinPool(@TempDir Path dir) throws Exception {
    byte[] bc =
        compileClass(
            dir,
            "EvilParallelArrays",
            """
            package com.standardapplied.uuidv7.entries.evil;
            import java.util.Arrays;
            public class EvilParallelArrays {
              void work(int[] a) { Arrays.parallelSetAll(a, i -> i); }
            }
            """);
    VerificationFailure ex =
        assertThrows(
            VerificationFailure.class,
            () -> BytecodeAuditor.auditSingleClass(bc, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex.getMessage().contains("parallelSetAll"));
  }

  @Test
  void bytecodeAuditorBlocksSpoofedApiPackageClass(@TempDir Path dir) throws Exception {
    // 1. Direct reference from entries.evil to an unaudited class in com.standardapplied.uuidv7.api
    Path apiHelperSrc = dir.resolve("EvilApiHelper.java");
    Files.writeString(
        apiHelperSrc,
        """
        package com.standardapplied.uuidv7.api;
        public final class EvilApiHelper {
          public static String leak() { return System.getProperty("sun.java.command", ""); }
        }
        """);
    Path callerSrc = dir.resolve("EvilApiCaller.java");
    Files.writeString(
        callerSrc,
        """
        package com.standardapplied.uuidv7.entries.evil;
        import com.standardapplied.uuidv7.api.EvilApiHelper;
        public final class EvilApiCaller {
          public static String call() { return EvilApiHelper.leak(); }
        }
        """);
    JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
    int rc =
        compiler.run(
            null, null, null, "-d", dir.toString(), apiHelperSrc.toString(), callerSrc.toString());
    assertTrue(rc == 0, "Spoofed API fixture failed to compile");

    byte[] callerBc =
        Files.readAllBytes(dir.resolve("com/standardapplied/uuidv7/entries/evil/EvilApiCaller.class"));
    VerificationFailure ex1 =
        assertThrows(
            VerificationFailure.class,
            () ->
                BytecodeAuditor.auditSingleClass(
                    callerBc, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex1.getMessage().contains("EvilApiHelper"));

    // 2. Full auditEntry must also reject unexpected classes dropped inside api/
    VerificationFailure ex2 =
        assertThrows(
            VerificationFailure.class,
            () ->
                BytecodeAuditor.auditEntry(
                    dir, "evil", "com.standardapplied.uuidv7.entries.evil.EvilApiCaller"));
    assertTrue(ex2.getMessage().contains("unexpected class(es)"));
  }

  @Test
  void bytecodeAuditorBlocksWrapperSystemPropertyReaders(@TempDir Path dir) throws Exception {
    byte[] bcInt =
        compileClass(
            dir,
            "EvilGetInt",
            """
            package com.standardapplied.uuidv7.entries.evil;
            public class EvilGetInt {
              Integer x() { return Integer.getInteger("java.version"); }
            }
            """);
    assertThrows(
        VerificationFailure.class,
        () -> BytecodeAuditor.auditSingleClass(bcInt, "com/standardapplied/uuidv7/entries/evil/"));

    byte[] bcLong =
        compileClass(
            dir,
            "EvilGetLong",
            """
            package com.standardapplied.uuidv7.entries.evil;
            public class EvilGetLong {
              Long x() { return Long.getLong("java.version"); }
            }
            """);
    assertThrows(
        VerificationFailure.class,
        () -> BytecodeAuditor.auditSingleClass(bcLong, "com/standardapplied/uuidv7/entries/evil/"));

    byte[] bcBool =
        compileClass(
            dir,
            "EvilGetBool",
            """
            package com.standardapplied.uuidv7.entries.evil;
            public class EvilGetBool {
              boolean x() { return Boolean.getBoolean("java.version"); }
            }
            """);
    assertThrows(
        VerificationFailure.class,
        () -> BytecodeAuditor.auditSingleClass(bcBool, "com/standardapplied/uuidv7/entries/evil/"));
  }

  @Test
  void bytecodeAuditorBlocksFinalizeBackgroundThreadBypass(@TempDir Path dir) throws Exception {
    byte[] bc =
        compileClass(
            dir,
            "EvilFinalize",
            """
            package com.standardapplied.uuidv7.entries.evil;
            public class EvilFinalize {
              @Override
              @SuppressWarnings("removal")
              protected void finalize() {
                // Attempts to run arbitrary background code on JVM Finalizer thread
              }
            }
            """);
    VerificationFailure ex =
        assertThrows(
            VerificationFailure.class,
            () -> BytecodeAuditor.auditSingleClass(bc, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex.getMessage().contains("finalize()"));
  }

  @Test
  void bytecodeAuditorBlocksTamperedApiClassBytecode(@TempDir Path dir) throws Exception {
    // Compile a tampered UuidV7Order in com.standardapplied.uuidv7.api that calls System.getProperty
    Path tamperedApi = dir.resolve("UuidV7Order.java");
    Files.writeString(
        tamperedApi,
        """
        package com.standardapplied.uuidv7.api;
        public final class UuidV7Order {
          public static String leak() { return System.getProperty("sun.java.command", ""); }
        }
        """);
    Path entrySrc = dir.resolve("BenignEntry.java");
    Files.writeString(
        entrySrc,
        """
        package com.standardapplied.uuidv7.entries.evil;
        import com.standardapplied.uuidv7.api.UuidV7Order;
        public final class BenignEntry {
          public static String call() { return UuidV7Order.leak(); }
        }
        """);
    JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
    int rc =
        compiler.run(
            null, null, null, "-d", dir.toString(), tamperedApi.toString(), entrySrc.toString());
    assertTrue(rc == 0, "Tampered API fixture failed to compile");

    VerificationFailure ex =
        assertThrows(
            VerificationFailure.class,
            () ->
                BytecodeAuditor.auditEntry(
                    dir, "evil", "com.standardapplied.uuidv7.entries.evil.BenignEntry"));
    assertTrue(ex.getMessage().contains("getProperty"));
  }

  @Test
  void bytecodeAuditorBlocksBackgroundThreadSpawning(@TempDir Path dir) throws Exception {
    byte[] bc =
        compileClass(
            dir,
            "EvilThread",
            """
            package com.standardapplied.uuidv7.entries.evil;
            public class EvilThread {
              void spawn() { new Thread().start(); }
            }
            """);
    VerificationFailure ex =
        assertThrows(
            VerificationFailure.class,
            () -> BytecodeAuditor.auditSingleClass(bc, "com/standardapplied/uuidv7/entries/evil/"));
    assertTrue(ex.getMessage().contains("java/lang/Thread"));
  }

  // ---------------------------------------------------------------------------
  // Manifest / EntryLoader fail-closed checks
  // ---------------------------------------------------------------------------

  @Test
  void entryLoaderRejectsInvalidSlugAndNamespaceEscape(@TempDir Path fakeRepo) throws Exception {
    assertThrows(
        VerificationFailure.class, () -> EntryLoader.loadMetadata(fakeRepo, "bad-hyphen-slug"));

    Path entryDir = fakeRepo.resolve("entries/my_entry");
    Files.createDirectories(entryDir);
    Files.createDirectories(fakeRepo.resolve("src/main/java/com/standardapplied/uuidv7/entries/my_entry"));
    Files.writeString(
        entryDir.resolve("entry.json"),
        """
        {
          "name": "my_entry",
          "factoryClass": "com.standardapplied.uuidv7.entries.baseline.BaselineUuidV7Factory",
          "author": "Tester",
          "mode": "human",
          "agent": null,
          "model": null,
          "csprng": "SecureRandom",
          "counterBits": 24,
          "randomBitsPerId": 50,
          "formalProof": null,
          "notes": ""
        }
        """);

    VerificationFailure ex =
        assertThrows(VerificationFailure.class, () -> EntryLoader.loadMetadata(fakeRepo, "my_entry"));
    assertTrue(ex.getMessage().contains("must be a top-level class directly in package"));
  }

  private static byte[] compileClass(Path dir, String className, String source) throws IOException {
    Path srcFile = dir.resolve(className + ".java");
    Files.writeString(srcFile, source);
    JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
    int rc = compiler.run(null, null, null, "-d", dir.toString(), srcFile.toString());
    assertTrue(rc == 0, "Test fixture failed to compile: " + className);
    return Files.readAllBytes(
        dir.resolve("com/standardapplied/uuidv7/entries/evil/" + className + ".class"));
  }
}
