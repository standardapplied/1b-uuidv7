# The One Billion UUIDv7 Challenge

Inspired by Gunnar Morling's [One Billion Row Challenge (1BRC)](https://github.com/gunnarmorling/1brc),
**1B-UUIDv7** is a pure **Java 25+** systems optimization challenge for **coding agents (and humans)**.

The goal: build the fastest [RFC 9562](https://www.rfc-editor.org/rfc/rfc9562.html) **UUIDv7**
generator on a single shared concurrent instance across two workloads—raw `UUID next()` and
caller-buffer canonical 36-byte lowercase ASCII `nextAscii(byte[], int)`—while passing the
automated verification gauntlet, in-benchmark randomized validation, and cryptographic code review.

---

## Why UUIDv7?

UUIDv7 looks like 40 lines of bit-packing. In practice, it sits at the intersection of five
competing systems constraints:

1. Global real-time linearizability
2. Cryptographic randomness (RFC 9562 §6.9 SHOULD; mandatory challenge rule)
3. Bounded wall-clock drift
4. Adversarial clock resilience
5. Canonical 36-byte lowercase ASCII formatting

---

## Verification Architecture

Every entry must pass **Layer 0** (pre-classload bytecode allowlist), **Layers 1–5** (isolated
child JVM with stdin-delivered 128-bit nonce receipt and hard timeout), and **in-benchmark
randomized validation**, followed by **human cryptographic code review** for leaderboard admission:

| Layer | Boundary | What It Checks |
|---|---|---|
| **Layer 0: Bytecode Allowlist** | Parent JVM (pre-classload) | Strict manifest schema + JDK 25 `java.lang.classfile` allowlist over every `.class` in `entries.<slug>` (plus integrity check on the three public `api` classes). Allows `MethodHandles.Lookup.findVarHandle`/`findStaticVarHandle` while filtering dynamic finders/`defineClass`, `Unsafe`, reflection, JNI, FFM, `Runtime`, `System.exit`/`getProperty`, `Integer.getInteger`/`Long.getLong`/`Boolean.getBoolean`, `StackWalker`, I/O, background threads, `Arrays.parallel*`, and JDK non-crypto PRNGs. Computes artifact SHA-256. |
| **Layer 1: Structure & Format** | Child JVM | `ver=7`, `var=10`, strict lowercase ASCII, randomized buffer sizes/offsets/sentinels, pre-call 36-byte buffer poisoning, null/overflow bounds, shared `next()`/`nextAscii()` state. |
| **Layer 2: Clock Chaos** | Child JVM | Epoch `0`, pre-1970 negatives (`Long.MIN_VALUE`), 100k frozen burst, backward NTP jumps, `2^47` sign crossing, forward leaps, symmetric jitter, `2^48 - 1` / `Long.MAX_VALUE` rejection and recovery. |
| **Layer 3: Linearizability** | Child JVM | Concurrent first-call init, 800k concurrent uniqueness + per-thread order, atomic-max real-time handoff probe, phase-barrier ordering, exact instrumented invocation/response history checker (2/8/16 threads), concurrent clock chaos. |
| **Layer 4: Bounded Drift** | Child JVM | Sustained 1T & 8T bursts across both `next()` and `nextAscii()` with randomized bracketed sampling `[wallBefore - 1 ms, wallAfter + 50 ms]`, plus 30 ms idle-resume checks. |
| **Layer 5: Randomness Sanity** | Child JVM | Fresh-tick `rand_a` diversity, cross-instance & cross-thread independence, and statistical sanity checks on both `next()` and `nextAscii()` lower 32 bits (monobit Z, per-lane byte Chi-squared, adjacent-XOR balance, lag-1 Pearson autocorrelation). |
| **In-Bench Validation** | Scored JVM | `SecureRandom`-seeded randomized sampling (~1 in 256 calls) during scored runs enforcing structure, strict ASCII parse, per-thread monotonicity, and both-direction drift; consumes all 36 ASCII bytes via `VarHandle` bulk loads. |
| **Formal Verification *(optional)*** | CI (`./verify-formal.sh`, `./verify-lean.sh`) | Bounded TLA+ concurrency model checking via pinned TLC v1.8.0 (deadlock checking enabled) and full-width Lean 4.16.0 proofs (`BitVec 48`/`24`/`50`/`64`/`128`, zero `sorryAx`). |

> **Scope note:** Layer 0 is a restricted bytecode API filter, and Layer 5's statistical battery
> catches gross defects—neither replaces process isolation or code review. **Human engineering and
> cryptographic review** is a mandatory merge gate for the official leaderboard.

[`AntiCheatSelfTest.java`](src/test/java/com/standardapplied/uuidv7/AntiCheatSelfTest.java) tests
the gauntlet directly against deliberate violation fixtures (including `MethodHandles.Lookup`
reflection/class-definition, `Runtime.halt`, `RandomGenerator.of`, `new Random()`/`extends Random`,
Unicode escapes, text-block quote tricks, `System.getProperty`, background threads, stale clocks,
thread-local counter slabs, 12-bit drift runaway, and zero-reset counters).

---

## Reference Baseline (`entries/baseline`)

[`BaselineUuidV7Factory.java`](src/main/java/com/standardapplied/uuidv7/entries/baseline/BaselineUuidV7Factory.java)
implements RFC 9562 §6.2 Method 1:

```
MSB (64 bits): [48-bit unix_ts_ms] [4-bit ver=0111] [12-bit counter_hi]
LSB (64 bits): [2-bit var=10]      [12-bit counter_lo] [50-bit CSPRNG]
```

- **24-bit monotonic counter** (`rand_a` + top 12 bits of `rand_b`), randomly seeded with a `0` MSB
  guard bit on fresh logical milliseconds (capacity **8,388,609–16,777,216 IDs/ms**).
- **50 bits of fresh CSPRNG per ID**, drawn before entering the monitor for full exception
  atomicity.
- **Dual Formal Verification — TLA+ (Bounded Concurrency) + Lean 4 (Full-Width Arithmetic):**
  - **TLA+ ([`formal/tla/UuidV7.tla`](formal/tla/UuidV7.tla) & [`formal/sail_aes_combiner/SailCombiner.tla`](formal/sail_aes_combiner/SailCombiner.tla)):** TLC v1.8.0 (deadlock checking enabled, SHA-256 pinned) exhaustively checks **727,300 states (408,118 distinct)** for `baseline` across 3 configs and **1,090,736 states (560,869 distinct)** for `sail_aes_combiner` across 2-thread and 3-thread configs (covering waiter takeover and multi-waiter batching), with **0 errors**.
  - **Lean 4 ([`formal/lean/UuidV7Proof.lean`](formal/lean/UuidV7Proof.lean)):** Machine-checked **full-width** proofs across all `BitVec 48` timestamps, `BitVec 24` counters, and `BitVec 50` random suffixes (**13 theorems**, zero `sorryAx`; axioms in `{propext, Classical.choice, Quot.sound, Lean.ofReduceBool}` via `bv_decide`): exact RFC 9562 field round-trips, pairwise-to-`BitVec 128` ordering equivalence, unconditional 128-bit order preservation, slot injectivity, strict sequential state-transition monotonicity without wraparound, exact exhaustion iff, `≥ 8,388,609` seed capacity, and lowercase hex nibble round-trip.

---

## Leaderboard

Reference machine: **Temurin JDK 25.0.5.1 LTS**, Linux x86_64, **8 online CPUs** (AMD Ryzen 9
7950X3D), `-Xms1g -Xmx1g -XX:+AlwaysPreTouch`, `--standard` preset (10M IDs × 5 rounds, 2 warmup
rounds, ~39k randomized in-bench validation & latency samples/round). **Score** is the normalized
geometric mean speedup over `baseline` (`baseline = 100.0`).

| # | Entry | Mode | Evidence | Score | `next()` 1T | `next()` 8T | `nextAscii()` 1T | `nextAscii()` 8T | 8T `next()` p99.9 | Drift (ms) |
|---:|---|---|:---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `sail_aes_combiner` (SAIL) | Hybrid | TLA+ & Lean 4 | **396.4** | 37.46 M/s | 11.36 M/s | 27.18 M/s | 11.93 M/s | 5.12 µs | [+0, +0] |
| 2 | `baseline` (SAIL) | Human | TLA+ & Lean 4 | 100.0 | 7.45 M/s | 3.58 M/s | 6.20 M/s | 3.38 M/s | 147.5 µs | [+0, +0] |

*(`sail_aes_combiner` pairs per-thread AES-256-CTR with 4 MiB periodic rekeying, cache-line-isolated
fixed-slot publication-array flat combining, and 5-store SWAR `VarHandle` ASCII formatting — 3.96×
geometric-mean speedup over `baseline` with 0 ms GC on 1T, while leaving substantial 8-thread
scaling headroom to beat.)*

---

## Quickstart

Requires **Java 25+** and **Maven 3.9+** (zero external Java runtime dependencies). Optional
`./verify-lean.sh` additionally requires **Lean 4.16.0** and **Python 3**.

```bash
# 1. Run unit tests (baseline golden vectors, rollover/exhaustion, histogram, anti-cheat fixtures)
mvn test

# 2. Run Layer 0 bytecode allowlist + Layers 1-5 isolated child-JVM verification
./verify.sh baseline

# 3. Run formal verification (pinned TLA+ TLC concurrency models + full-width Lean 4 proofs)
./verify-formal.sh
./verify-lean.sh

# 4. Run reproducible benchmark with randomized in-bench validation
./bench.sh baseline --quick      # 2M IDs x 3 rounds (fast iteration)
./bench.sh baseline --standard   # 10M IDs x 5 rounds (official 4-workload score)
./bench.sh baseline --1b         # 1B IDs x 3 rounds on 8 threads (immutable headline preset)
```

### Running with a Coding Agent

See [`AGENTS.md`](AGENTS.md) for the agent contract and iteration loop:

> *"Read `AGENTS.md` and `RULES.md`. Create a new entry in `entries/<slug>` using an approved
> CSPRNG that maximizes `next()` and `nextAscii()` throughput on 1 and 8 threads while passing
> `./verify.sh <slug>` and `./bench.sh <slug> --standard`."*

---

## Documentation

- [`RULES.md`](RULES.md) — Normative RFC 9562 requirements vs. challenge rules, clock/drift model,
  CSPRNG policy, and official scoring formula
- [`AGENTS.md`](AGENTS.md) — Concise contract and iteration loop for AI coding agents
- [`formal/tla/README.md`](formal/tla/README.md) — Bounded TLA+ concurrency models, invariants, and TLC configs
- [`formal/lean/README.md`](formal/lean/README.md) — Full-width Lean 4 bit-packing & state-transition proofs
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — Submission layout and PR checklist

## License

MIT — Copyright (c) 2026 [Standard Applied Intelligence Labs](https://standardapplied.com).
