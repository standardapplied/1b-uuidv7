# Bounded Formal Verification (TLA+)

`UuidV7.tla` is a TLA+ specification of SAIL's baseline concurrent UUIDv7 state machine and
bit-packing algebra, checked exhaustively on finite bounded configurations with the TLA+ model
checker (**TLC**).

> **Scope note:** TLC exhaustively explores finite bounded models (fixed thread counts, call
> counts, and scaled bit widths). This provides bounded model-checking evidence for the concurrent
> algorithm and packing algebra; it is **not** a machine-checked proof of Java bytecode, arbitrary
> execution lengths, or JVM monitor fairness. Complement it with the Java boundary and concurrency
> suites (`./verify.sh`).

## What is modeled

`UuidV7.tla` models non-atomic multi-step execution under an adversarial non-deterministic clock
(`rawNow ∈ {-1 .. MaxTs + 1}`):

1. **`Invoke(t)`** — snapshots all already-completed calls into `hbBefore[cid]` (exact real-time
   happens-before relation).
2. **`ReadClock(t)`** — samples an adversarial wall clock outside the monitor (pre-epoch negative,
   frozen, backward jumps, forward leaps, `MaxTs`, and out-of-range `MaxTs + 1`).
3. **`RejectOutOfRange(t)`** — raises an explicit rejection for `rawNow > MaxTs` without mutating
   shared state, allowing subsequent recovery.
4. **`AcquireSlot(t)`** — atomically updates `(lastTs, counter)` inside the monitor: random
   guard-bit seeding on fresh timestamps, counter increment, logical timestamp rollover on counter
   exhaustion, or explicit terminal exhaustion at `(MaxTs, MaxCnt)`.
5. **`AssembleReturn(t)`** — draws non-deterministic trailing random bits **outside** the monitor
   and packs the RFC 9562 `(msb, lsb)` fields.

## Verified properties (Deadlock Checking Enabled)

| Property | Kind | Meaning |
|---|---|---|
| `TypeOK` | Safety | All 15 shared and local variables stay inside exact domains, including packed `resMsb`/`resLsb` bit-width bounds |
| `OutcomeDisjointness` | Safety | `completed`, `exhausted`, and `rejected` are disjoint; exhaustion only occurs at `(MaxTs, MaxCnt)` |
| `Rfc9562Structure` | Safety | Every returned UUID decodes back to exact `ts`, `version = 7`, `variant = 10`, and `cnt` |
| `GlobalUniqueness` | Safety | No two distinct completed calls ever return the same `(msb, lsb)` |
| `GlobalRealTimeLinearizability` | Safety | If call `A` completes before call `B` invokes (on *any* thread), `unsigned128(A) < unsigned128(B)` |
| `BitPackingOrderPreserving` | Safety | `(tsA, cntA) < (tsB, cntB)` implies `unsigned128(A) < unsigned128(B)` regardless of outside-lock random bits |
| `NoSilentWraparound` | Safety | Completed timestamps never exceed current `lastTs` |
| `MonotonicState` | Action | On every step, `(lastTs, counter)` never regresses |
| `EventualOutcome` | Liveness | Under weak fairness, every invoked call reaches `completed`, `exhausted`, or `rejected` |

## Model Configurations

- **`UuidV7.cfg`** (`Threads={1,2}, MaxCallsPerThread=2, MaxTs=1`): Concurrent interleavings,
  cross-thread real-time linearizability, outside-lock assembly overtaking, and rollover/exhaustion.
- **`UuidV7_3Threads.cfg`** (`Threads={1,2,3}, MaxCallsPerThread=1, MaxTs=1`): 3-thread
  simultaneous contention and out-of-range rejection under concurrency.
- **`UuidV7_Rollover.cfg`** (`Threads={1}, MaxCallsPerThread=6, MaxTs=2`): Deep execution covering
  counter rollover, post-rollover successful calls, terminal exhaustion at `(MaxTs, MaxCnt)`,
  repeated exhaustion, and out-of-range rejection + recovery.

## Running TLC

```bash
./verify-formal.sh
```

`verify-formal.sh` verifies the pinned SHA-256 checksum of `tla2tools.jar` (v1.8.0), runs TLC with
deadlock checking enabled, and automatically discovers and checks every `.cfg` file under `formal/`.
