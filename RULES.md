# 1B-UUIDv7 Rules & Specification

Every submission to **1B-UUIDv7** must satisfy **all** rules below on a single shared
`UuidV7Generator` instance. Passing the automated verification gauntlet (`./verify.sh <slug>`) and
in-benchmark validation is mandatory before any score counts; **manual engineering and cryptographic
review** is also required for official leaderboard admission.

Throughout this specification, **RFC 9562 normative requirements** are distinguished from
**RFC 9562 recommendations (`SHOULD`)** and **additional challenge rules**.

---

## 1. Runtime, Bytecode Allowlist, & Submission Rules

- **Java 25+ strictly only** (compiled and executed on OpenJDK 25 with `--add-modules jdk.incubator.vector`).
- **Zero external runtime dependencies.** Submissions are audited at the **compiled bytecode level**
  via JDK 25's `java.lang.classfile` API (`BytecodeAuditor`) *before* any submission class is
  loaded.
- **Strict API allowlist:** Only safe core `java.lang.*` / `java.nio.*` / `java.util.*` value &
  concurrency primitives, approved `java.security.*` / `javax.crypto.*` primitives,
  `VarHandle`, and `jdk.incubator.vector.*` are permitted.
  - **Blocked at bytecode level:** `sun.misc.Unsafe`, `jdk.internal.*`, `java.lang.reflect.*`,
    `MethodHandles.privateLookupIn`, `MethodHandles.Lookup` dynamic finders/`defineClass`
    (only `findVarHandle` and `findStaticVarHandle` are permitted), JNI (`native` methods),
    `java.lang.foreign.*`, `Runtime`, `ProcessBuilder`, `StackWalker`, `System.exit`,
    `System.getProperty`, `System.getenv`, `Integer.getInteger`/`Long.getLong`/`Boolean.getBoolean`,
    file/network I/O, non-crypto PRNGs (`new Random()`, `extends Random`, `ThreadLocalRandom`,
    `SplittableRandom`, `java.util.random.*`), `Arrays.parallel*`, `finalize()` overrides, and
    **background threads / executors** (`new Thread`, `Thread.ofPlatform`, `Thread.ofVirtual`,
    `Executors`, `ForkJoinPool`).
- **Isolated instances & constructor hygiene:**
  - `UuidV7Factory.create(LongSupplier)` is the sole factory entry point (called by both verifier
    and benchmark harness, with `System::currentTimeMillis` in live runs).
  - Separate `create(...)` instances MUST NOT share mutable generation state.
  - `create(...)` is timed and reported; pre-generating bulk UUIDs or pre-filling massive random
    buffers in `create(...)` or static initializers is disallowed.
- **Self-contained package layout (zero PR merge conflicts):**
  - Slug must match `^[a-z][a-z0-9_]{1,31}$` (valid lowercase Java package segment; use underscores,
    not hyphens).
  - Source files under `src/main/java/com/standardapplied/uuidv7/entries/<slug>/`.
  - Top-level factory class directly inside `com.standardapplied.uuidv7.entries.<slug>`.
  - Strict manifest at `entries/<slug>/entry.json`.

---

## 2. RFC 9562 Structure & ASCII Formatting

Every UUID produced by `next()` and `nextAscii(byte[], int)` MUST conform to
[RFC 9562 §5.7](https://www.rfc-editor.org/rfc/rfc9562.html#section-5.7):

```
 0                   1                   2                   3
 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
|                           unix_ts_ms                          |
+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
|          unix_ts_ms           |  ver  |       rand_a          |
+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
|var|                        rand_b                             |
+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
|                            rand_b                             |
+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
```

- `unix_ts_ms` (48 bits): unsigned big-endian Unix epoch milliseconds (`0 .. 2^48 - 1`). *(RFC MUST)*
- `ver` (4 bits): `0111` (`7`). *(RFC MUST)*
- `var` (2 bits): `10` (RFC 9562 variant). *(RFC MUST)*
- `nextAscii(byte[] dst, int offset)` *(challenge rule)*:
  - Writes exact 36-byte canonical **lowercase** ASCII (`xxxxxxxx-xxxx-7xxx-yxxx-xxxxxxxxxxxx`)
    into the caller-provided buffer `dst[offset .. offset + 35]`.
  - Zero allocation is an **optimization objective** for `nextAscii()`, not a hard gate (the
    baseline inherits the allocating `UUID.toString()` default).
  - MUST preserve all bytes outside `[offset, offset + 36)`.
  - MUST throw `NullPointerException` for null `dst` and `IndexOutOfBoundsException` for invalid
    `offset` (including overflowing positive offsets), without mutating `dst` or consuming a
    sequence slot.
  - Calls to `next()` and `nextAscii()` on the same instance MUST share one linearizable state.

---

## 3. Global Real-Time Linearizability & Uniqueness *(Challenge Rule)*

On a single shared `UuidV7Generator` instance accessed concurrently by arbitrary threads:

1. **Strict Uniqueness:** No two successful invocations ever return the same 128-bit UUID.
2. **Global Real-Time Linearizability:** If successful invocation `A` returns before successful
   invocation `B` starts—even on **different threads**—then
   `UuidV7Order.compareUnsigned(A, B) < 0` (canonical unsigned 128-bit big-endian order, identical
   to lowercase ASCII lexicographical order).
   - Per-thread pre-reserved counter slabs violate global real-time linearizability.
   - Overlapping concurrent calls may linearize in any order relative to each other (e.g., a
     properly designed flat-combining protocol that only batches *currently overlapping* waiters
     can preserve linearizability, provided request admission, slot assignment, and completion
     maintain happens-before visibility).

---

## 4. Clock Semantics, Fault Policy, & Bounded Drift *(Challenge Rule)*

### Injected Clock Contract (Verification)
- Pre-1970 negative timestamps (including `Long.MIN_VALUE`) clamp to `0`.
- Clocks exceeding `2^48 - 1` (`0xFFFF_FFFF_FFFFL`, including `Long.MAX_VALUE`) MUST throw
  `IllegalStateException` without mutating state, leaving the generator recoverable on subsequent
  valid clock readings.
- Backward clock steps and frozen clocks MUST preserve strict monotonicity (e.g., via counter
  increment and logical timestamp advancement per RFC 9562 §6.2).
- Exhaustion at `(2^48 - 1, MAX_COUNTER)` MUST throw `IllegalStateException` without wrapping to
  `0` and remain exhausted on repeated calls.
- Forward clock jumps MUST be reflected on the next invocation (operation-count-only clock caches
  that ignore forward leaps or go stale across idle pauses are disallowed).

### Production Wall-Clock Drift Contract
- Under a non-decreasing production wall clock (normal system execution without large NTP backward
  steps), any invocation bracketed by wall-clock readings `[wallBefore, wallAfter]` MUST satisfy:
  ```
  wallBefore - 1 ms  <=  unix_ts_ms  <=  wallAfter + 50 ms
  ```
- *Note on real-world NTP rollbacks:* If an external system clock steps backward by more than 50 ms,
  strict monotonicity takes precedence over the upper drift bound until real time catches up.
- *Note on counter width:* RFC 9562 does not ban 12-bit counters; however, a 12-bit counter caps at
  4,096 IDs/ms (~4.1M/s), so high-throughput entries need a wider counter (RFC 9562 §6.2 permits up
  to 42 counter bits) to satisfy the `+50 ms` drift gate under burst load.

---

## 5. Cryptographic Randomness & Unguessability

RFC 9562 §6.9 states that implementations **SHOULD** use a CSPRNG, and §6.2 recommends dedicated
counters between 12 and 42 bits (leaving at least 32 random bits) alongside sub-millisecond
timestamp / monotonic random alternatives (Methods 2 and 3). **This challenge makes CSPRNG usage
and randomized fresh-millisecond initialization mandatory:**

1. **Minimum 32 fresh CSPRNG bits per UUID:** The lower 32 bits of `rand_b` MUST be fresh,
   independent output from an approved CSPRNG on every invocation. Any dedicated RFC 9562 §6.2
   Method 1 counter MUST stay within `12..42` bits (manifests accept `counterBits` in `0..42` so
   Method 2/3 or hybrid designs can report their exact counter width honestly while keeping
   `counterBits + randomBitsPerId <= 74`).
2. **Randomized counter initialization:** On fresh logical millisecond ticks, the monotonic counter
   (including `rand_a`) MUST be randomly initialized (e.g., with an MSB guard bit per RFC 9562 §6.2)
   rather than deterministically resetting to `0`.
3. **Approved cryptographic primitives** (seeded from OS entropy via `SecureRandom`):
   - `java.security.SecureRandom` directly
   - AES-CTR / CTR_DRBG via `javax.crypto.Cipher`
   - ChaCha20 (via `javax.crypto.Cipher` or pure Java / Vector API RFC 8439 implementation)
   - SHA-256 / SHA-512 / SHAKE / HMAC_DRBG (`MessageDigest` / `Mac`)
   - BLAKE3 keyed / XOF mode (pure Java implementation)
   - Periodic rekeying / fast key erasure is strongly encouraged.
4. **Honest scope of verification:** Bytecode auditing blocks JDK non-crypto PRNGs, and Layer 5's
   statistical battery catches gross defects—**but statistical tests cannot prove cryptographic
   unpredictability** (a hand-rolled non-crypto mixer can pass statistical tests). **Human
   cryptographic code review of the CSPRNG construction is a mandatory merge gate** for leaderboard
   admission.
5. **Security note (RFC 9562 §8):** UUIDv7 identifiers expose millisecond timestamps and counter
   increments; they are database/trace identifiers, not bearer secrets or authorization tokens.

---

## 6. Leaderboard Ranking & Disclosure

### Official Scoring
Official leaderboard runs execute on the reference machine under `--standard` (10M IDs × 5 rounds,
4 workloads: `next_1t`, `next_8t`, `nextAscii_1t`, `nextAscii_8t`) and `--1b` (1B IDs × 3 rounds,
8 threads). All four category throughputs are published, and the overall ranking uses the
**normalized geometric mean speedup over `baseline`** across the four standard workloads:

```
Score = 100 * ( (T_next_1t / B_next_1t) * (T_next_8t / B_next_8t)
              * (T_ascii_1t / B_ascii_1t) * (T_ascii_8t / B_ascii_8t) )^(1/4)
```

### Required Disclosure (`entries/<slug>/entry.json`)
Every manifest is strictly schema-validated (fail-closed) and must honestly disclose:
- `name` (must match directory slug) & `factoryClass` (must reside in `entries.<slug>`)
- `author`, `mode` (`"human"`, `"agent"`, or `"hybrid"`), `agent`, `model` (required for `agent`/`hybrid`)
- `csprng`, `counterBits` (`0..42`), `randomBitsPerId` (`32..74`, sum `<= 74`)
- `formalProof`: path under `formal/` to a checked specification, or `null`

### Formal Evidence Badges
- **Tested:** Passes Layer 0 bytecode allowlist, Layers 1–5 isolated runtime gauntlet, in-bench
  validation, and manual cryptographic review.
- **TLA+ (bounded):** Additionally includes a reviewed TLA+ concurrency model under
  `formal/<slug>/` that passes `./verify-formal.sh` in CI with deadlock checking enabled.
- **TLA+ & Lean 4:** Combines a bounded TLA+ concurrency model with machine-checked full-width
  Lean 4 bit-packing and sequential state-transition proofs passing `./verify-lean.sh` in CI.
