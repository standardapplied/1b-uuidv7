# Full-Width Machine-Checked Proofs (Lean 4)

`UuidV7Proof.lean` complements the bounded TLA+ concurrency models (`formal/tla/`,
`formal/sail_aes_combiner/`) with **full-width, machine-checked arithmetic and sequential
state-transition proofs** in **Lean 4.16.0** (zero external dependencies, zero `sorry`).

While TLC explores bounded concurrent thread interleavings at scaled bit widths, Lean 4 proves
bit-packing, unsigned 128-bit ordering, and sequential state-transition theorems across **all
48-bit timestamps (`BitVec 48`), all 24-bit counters (`BitVec 24`), and all 50-bit random
suffixes (`BitVec 50`)**.

> **Scope & trust base note:**
> - These proofs verify the mathematical transcription of the full-width bit-packing expressions
>   and sequential state transitions; they do **not** prove JVM concurrency, weak-memory ordering,
>   exception atomicity, cryptographic unpredictability, or the 5-store SWAR ASCII layout
>   (verified separately by TLA+, `./verify.sh`, Java golden tests, and cryptographic review).
> - Twelve of the thirteen theorems use Lean 4's `bv_decide` tactic, which depends on
>   `Lean.ofReduceBool` (compiler-assisted SAT certificate evaluation) in addition to Lean's core
>   axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorem 12 (`seed_capacity_at_least_8388609`)
>   depends only on `propext` and `Quot.sound`.

## Proved Theorems

| # | Theorem | What It Proves (Full Width) |
|---|---|---|
| 1 | `extract_ts_exact` | Top 48 bits of `packMsb` recover `ts : BitVec 48` losslessly |
| 2 | `extract_version_exact` | Version nibble is unconditionally `7` (`0b0111`) |
| 3 | `extract_variant_exact` | Variant bits are unconditionally `2` (`0b10`, RFC 9562) |
| 4 | `extract_cnt_exact` | Split 24-bit counter (`rand_a` + top 12 bits of `rand_b`) round-trips losslessly |
| 5 | `extract_rand50_exact` | Trailing 50 CSPRNG bits round-trip losslessly |
| 6 | `pair_lt_iff_u128_lt` | Pairwise unsigned `(msb, lsb)` comparison is logically equivalent to unsigned 128-bit `<` |
| 7 | `pack_order_preserving` | `(ts₁, cnt₁) < (ts₂, cnt₂)` implies `packUuid ts₁ cnt₁ r₁ < packUuid ts₂ cnt₂ r₂` for arbitrary `r₁, r₂ : BitVec 50` |
| 8 | `pack_injective_on_slot` | Distinct `(ts, cnt)` slots never collide even with identical random suffixes |
| 9 | `nextState_strictly_monotonic` | Every successful transition from an active state strictly advances `(ts, cnt)` with zero 48-bit or 24-bit wraparound |
| 10 | `nextState_exhausted_iff` | Terminal exhaustion occurs iff clock is in range and state is `(2^48 - 1, 2^24 - 1)` |
| 11 | `transition_implies_strict_uuid_order` | End-to-end sequential composition: every successful transition yields a strictly larger 128-bit UUID |
| 12 | `seed_capacity_at_least_8388609` | Every 23-bit guard-bit-0 seed guarantees `≥ 8,388,609` IDs/ms before rollover |
| 13 | `hex_nibble_valid_and_roundtrip` | 4-bit lowercase ASCII hex nibble encoding produces valid `'0'..'9' / 'a'..'f'` bytes and round-trips |

## Prerequisites & Running

Requires **Lean 4.16.0** (`leanprover/lean4:v4.16.0`, via `elan` or direct release tarball) and
**Python 3**:

```bash
./verify-lean.sh
```
