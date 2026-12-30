# AGENTS.md

Instructions for AI coding agents building an entry for **1B-UUIDv7**.

## Goal

Maximize throughput across all four workloads (`next_1t`, `next_8t`, `nextAscii_1t`,
`nextAscii_8t`) on a single shared `UuidV7Generator` instance while satisfying every rule in
`RULES.md`.

## Contract

1. Read `RULES.md` and the core interfaces:
   - `src/main/java/com/standardapplied/uuidv7/api/UuidV7Generator.java`
   - `src/main/java/com/standardapplied/uuidv7/api/UuidV7Factory.java`
   - `src/main/java/com/standardapplied/uuidv7/api/UuidV7Order.java`
   - `src/main/java/com/standardapplied/uuidv7/entries/baseline/BaselineUuidV7Factory.java`
2. Choose a slug matching `^[a-z][a-z0-9_]{1,31}$` (lowercase letters, digits, underscores — no
   hyphens, since it is a Java package segment).
3. Add **only** your own files (do not modify shared API, verifier, harness, or other entries):
   - Source: `src/main/java/com/standardapplied/uuidv7/entries/<slug>/<YourFactory>.java`
   - Manifest: `entries/<slug>/entry.json` (disclose `"mode": "agent"` or `"hybrid"` with non-null
     `"agent"` and `"model"`).
   - Optional TLA+ proof: `formal/<slug>/<Spec>.tla` + `.cfg`.

## Iteration Loop

```bash
./verify.sh <slug>               # Layer 0 bytecode allowlist + Layers 1-5 isolated child JVM
./bench.sh <slug> --quick        # Fast 2M-ID iteration with in-bench validation
./bench.sh <slug> --standard     # Official 10M-ID x 5-round benchmark
./bench.sh <slug> --1b           # Immutable 1B-ID x 3-round headline run (8 threads)
./verify-formal.sh               # If you added a TLA+ spec under formal/<slug>/
```

## Hard Constraints

- **Bytecode allowlist (Layer 0):** Runs via JDK 25 `java.lang.classfile` before class loading.
  Only the three public `api` types (`UuidV7Factory`, `UuidV7Generator`, `UuidV7Order`), standard
  value/math/atomic/lock types, `VarHandle`, `MethodHandles.Lookup.findVarHandle` /
  `findStaticVarHandle`, approved `java.security.*` / `javax.crypto.*` primitives, and
  `jdk.incubator.vector.*` are permitted. `Unsafe`, reflection, `MethodHandles.Lookup` dynamic
  finders/`defineClass`, JNI, FFM, `Runtime`, `System.exit`, `System.getProperty`,
  `Integer.getInteger`/`Long.getLong`/`Boolean.getBoolean`, `StackWalker`, I/O, `Arrays.parallel*`,
  `finalize()` overrides, background threads/executors, and JDK non-crypto PRNGs (`new Random()`,
  `extends Random`, `ThreadLocalRandom`, `SplittableRandom`, `java.util.random.*`) are rejected.
- **Global real-time linearizability:** If call `A` returns before call `B` starts on any thread,
  `unsigned128(A) < unsigned128(B)`. Per-thread pre-reserved counter slabs are invalid.
- **Clock & drift:** Bracketed timestamps must remain within `[wallBefore - 1 ms, wallAfter + 50 ms]`
  on both `next()` and `nextAscii()`, including after idle pauses; forward injected clock leaps
  must be observed immediately.
- **Cryptographic randomness:** At least 32 fresh bits per UUID from an approved OS-seeded CSPRNG
  plus randomized counter initialization on fresh milliseconds. Hand-rolled non-crypto mixers are
  disallowed (enforced by human cryptographic code review).

## High-Leverage Optimization Directions

1. **Buffered hardware-accelerated CSPRNG:** Per-thread `AES/CTR/NoPadding` or `ChaCha20` buffer
   (via `javax.crypto.Cipher` or pure Java / Vector API RFC 8439) seeded from `SecureRandom` with
   periodic rekeying.
2. **Contention-reducing linearizable state machine:** Cache-line padding, lock-free CAS with
   adaptive backoff, or a linearizable flat-combining protocol batching *only currently overlapping*
   callers.
3. **SWAR / Vector API ASCII formatting:** Override `nextAscii(byte[], int)` with a 256-entry
   `short[]` hex-pair lookup table or `ByteVector` nibble conversion + `VarHandle` bulk stores
   (validating `dst` and `offset` before generating a slot).
4. **Wide RFC 9562 §6.2 counter (e.g. 24–42 bits):** Prevents burst timestamp runaway while keeping
   at least 32 fresh CSPRNG bits per ID.
