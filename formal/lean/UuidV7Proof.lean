/-
  Copyright (c) 2026 Standard Applied Intelligence Labs
  SPDX-License-Identifier: MIT

  Full-width machine-checked Lean 4 proofs for SAIL's RFC 9562 UUIDv7
  bit packing (48-bit timestamp, 24-bit counter, 50-bit CSPRNG), unsigned
  128-bit ordering preservation, counter capacity, sequential state-transition
  monotonicity across all 2^48 timestamps and 2^24 counters, and lowercase
  ASCII hex nibble encoding.

  Zero external dependencies (pure Lean 4.16.0 stdlib). Zero `sorry`.
  Trust base note: 12 theorems use `bv_decide` (which introduces `Lean.ofReduceBool`
  for compiler-assisted SAT certificate evaluation in addition to Lean's core axioms
  `propext`, `Classical.choice`, and `Quot.sound`).
-/

import Std.Tactic.BVDecide

namespace UuidV7

/-- Maximum 48-bit unsigned Unix epoch millisecond timestamp (2^48 - 1). -/
def maxTs : BitVec 48 := BitVec.allOnes 48

/-- Maximum 24-bit monotonic counter (2^24 - 1 = 0xFFFFFF). -/
def maxCnt : BitVec 24 := BitVec.allOnes 24

/-- Exact Java MSB packing expression:
    `long msb = (ts << 16) | 0x7000L | ((cnt >>> 12) & 0xFFFL)` -/
def packMsb (ts : BitVec 48) (cnt : BitVec 24) : BitVec 64 :=
  (ts.zeroExtend 64 <<< 16) ||| 0x7000#64 ||| ((cnt.zeroExtend 64 >>> 12) &&& 0xFFF#64)

/-- Exact Java LSB packing expression:
    `long lsb = 0x8000_0000_0000_0000L | (((long) (cnt & 0xFFF)) << 50) | rand50` -/
def packLsb (cnt : BitVec 24) (rand50 : BitVec 50) : BitVec 64 :=
  0x8000000000000000#64 ||| ((cnt.zeroExtend 64 &&& 0xFFF#64) <<< 50) ||| rand50.zeroExtend 64

/-- Canonical unsigned 128-bit big-endian UUID: `(msb ++ lsb)`. -/
def packUuid (ts : BitVec 48) (cnt : BitVec 24) (rand50 : BitVec 50) : BitVec 128 :=
  packMsb ts cnt ++ packLsb cnt rand50

/-- Strict lexicographical order on logical `(timestamp, counter)` slots. -/
def slotLt (a b : BitVec 48 × BitVec 24) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Pairwise unsigned 64-bit comparison matching `UuidV7Order.compareUnsigned`. -/
def uuidPairLt (msbA lsbA msbB lsbB : BitVec 64) : Prop :=
  msbA < msbB ∨ (msbA = msbB ∧ lsbA < lsbB)

/-! ## Part 1: Full-Width RFC 9562 Field Extraction Theorems -/

/-- Theorem 1: Extracting the top 48 bits recovers `ts` exactly for all inputs. -/
theorem extract_ts_exact (ts : BitVec 48) (cnt : BitVec 24) :
    (packMsb ts cnt) >>> 16 = ts.zeroExtend 64 := by
  unfold packMsb
  bv_decide

/-- Theorem 2: The 4-bit version nibble is unconditionally `7` (`0b0111`). -/
theorem extract_version_exact (ts : BitVec 48) (cnt : BitVec 24) :
    ((packMsb ts cnt) >>> 12) &&& 0xF#64 = 7#64 := by
  unfold packMsb
  bv_decide

/-- Theorem 3: The top 2 variant bits are unconditionally `2` (`0b10`, RFC 9562). -/
theorem extract_variant_exact (cnt : BitVec 24) (rand50 : BitVec 50) :
    (packLsb cnt rand50) >>> 62 = 2#64 := by
  unfold packLsb
  bv_decide

/-- Theorem 4: The 24-bit split counter (`rand_a` + top 12 bits of `rand_b`) round-trips losslessly. -/
theorem extract_cnt_exact (ts : BitVec 48) (cnt : BitVec 24) (rand50 : BitVec 50) :
    (((packMsb ts cnt) &&& 0xFFF#64) <<< 12) ||| (((packLsb cnt rand50) >>> 50) &&& 0xFFF#64)
      = cnt.zeroExtend 64 := by
  unfold packMsb packLsb
  bv_decide

/-- Theorem 5: The trailing 50 CSPRNG bits round-trip losslessly. -/
theorem extract_rand50_exact (cnt : BitVec 24) (rand50 : BitVec 50) :
    (packLsb cnt rand50) &&& 0x0003FFFFFFFFFFFF#64 = rand50.zeroExtend 64 := by
  unfold packLsb
  bv_decide

/-! ## Part 2: Canonical 128-Bit Order Preservation & Injectivity -/

/-- Theorem 6: `UuidV7Order.compareUnsigned(msbA, lsbA, msbB, lsbB) < 0` is
    logically equivalent to unsigned 128-bit `<` on `(msbA ++ lsbA)` and `(msbB ++ lsbB)`. -/
theorem pair_lt_iff_u128_lt (msbA lsbA msbB lsbB : BitVec 64) :
    uuidPairLt msbA lsbA msbB lsbB ↔ (msbA ++ lsbA) < (msbB ++ lsbB) := by
  unfold uuidPairLt
  bv_decide

/-- Theorem 7: Strict lexicographical slot ordering `(ts₁, cnt₁) < (ts₂, cnt₂)`
    unconditionally implies strict unsigned 128-bit UUID ordering for all pairs of
    full-width `(BitVec 48, BitVec 24, BitVec 50)` inputs, regardless of the trailing
    50 random bits (justifying outside-the-lock RNG generation). -/
theorem pack_order_preserving
    (ts₁ ts₂ : BitVec 48) (cnt₁ cnt₂ : BitVec 24) (r₁ r₂ : BitVec 50)
    (h : slotLt (ts₁, cnt₁) (ts₂, cnt₂)) :
    packUuid ts₁ cnt₁ r₁ < packUuid ts₂ cnt₂ r₂ := by
  unfold slotLt packUuid packMsb packLsb at *
  bv_decide

/-- Theorem 8: Distinct `(ts, cnt)` slots ALWAYS produce distinct 128-bit UUIDs,
    even if two invocations somehow drew identical 50-bit random suffixes. -/
theorem pack_injective_on_slot
    (ts₁ ts₂ : BitVec 48) (cnt₁ cnt₂ : BitVec 24) (r₁ r₂ : BitVec 50)
    (hne : (ts₁, cnt₁) ≠ (ts₂, cnt₂)) :
    packUuid ts₁ cnt₁ r₁ ≠ packUuid ts₂ cnt₂ r₂ := by
  intro heq
  have h1 : ts₁ = ts₂ := by
    have hts := congrArg (fun u => u.extractLsb' 80 48) heq
    unfold packUuid packMsb packLsb at hts
    revert hts
    bv_decide
  have h2 : cnt₁ = cnt₂ := by
    have hcnt := congrArg (fun u => (u.extractLsb' 64 12) ++ (u.extractLsb' 50 12)) heq
    unfold packUuid packMsb packLsb at hcnt
    revert hcnt
    bv_decide
  exact hne (Prod.ext h1 h2)

/-! ## Part 3: Full-Width State Machine Monotonicity & Exhaustion -/

inductive StepError where
  | clockOutOfRange
  | timestampExhausted
  deriving DecidableEq, Repr

/-- Exact full-width state transition of `BaselineUuidV7Generator` and `SailAesCombinerGenerator`.
    `state = none` models initial `lastTimestamp = -1L`; `state = some (ts, cnt)` models active state.
    `rawNow : Int` covers all signed 64-bit clocks including negative pre-1970 and `> 2^48 - 1`.
    `seed : BitVec 23` models `random.nextInt() & 0x007FFFFF` (MSB guard bit = 0). -/
def nextState
    (state : Option (BitVec 48 × BitVec 24))
    (rawNow : Int)
    (seed : BitVec 23) : Except StepError (BitVec 48 × BitVec 24) :=
  if rawNow > (maxTs.toNat : Int) then
    .error .clockOutOfRange
  else
    let nowNat : Nat := if rawNow < 0 then 0 else rawNow.toNat
    let now48 : BitVec 48 := BitVec.ofNat 48 nowNat
    let seed24 : BitVec 24 := seed.zeroExtend 24
    match state with
    | none => .ok (now48, seed24)
    | some (lastTs, lastCnt) =>
      if now48 > lastTs then
        .ok (now48, seed24)
      else if lastCnt < maxCnt then
        .ok (lastTs, lastCnt + 1#24)
      else if lastTs = maxTs then
        .error .timestampExhausted
      else
        .ok (lastTs + 1#48, seed24)

/-- Theorem 9: Every successful state transition from an active state strictly advances `(ts, cnt)`
    with zero 48-bit timestamp wraparound and zero 24-bit counter wraparound. -/
theorem nextState_strictly_monotonic
    (lastTs : BitVec 48) (lastCnt : BitVec 24) (rawNow : Int) (seed : BitVec 23)
    (nextTs : BitVec 48) (nextCnt : BitVec 24)
    (hok : nextState (some (lastTs, lastCnt)) rawNow seed = .ok (nextTs, nextCnt)) :
    slotLt (lastTs, lastCnt) (nextTs, nextCnt) := by
  unfold nextState at hok
  by_cases h1 : rawNow > (maxTs.toNat : Int)
  · rw [if_pos h1] at hok; cases hok
  · rw [if_neg h1] at hok
    dsimp only at hok
    let now48 : BitVec 48 := BitVec.ofNat 48 (if rawNow < 0 then 0 else rawNow.toNat)
    by_cases h2 : now48 > lastTs
    · rw [if_pos h2] at hok
      cases hok
      exact Or.inl h2
    · rw [if_neg h2] at hok
      by_cases h3 : lastCnt < maxCnt
      · rw [if_pos h3] at hok
        cases hok
        right
        refine ⟨rfl, ?_⟩
        unfold maxCnt at h3
        revert h3
        bv_decide
      · rw [if_neg h3] at hok
        by_cases h4 : lastTs = maxTs
        · rw [if_pos h4] at hok; cases hok
        · rw [if_neg h4] at hok
          cases hok
          left
          unfold maxTs at h4
          revert h4
          bv_decide

/-- Theorem 10: Terminal timestamp exhaustion occurs if and only if the clock is in range,
    not ahead of `lastTs`, and the generator is already at `(maxTs, maxCnt)`. -/
theorem nextState_exhausted_iff
    (lastTs : BitVec 48) (lastCnt : BitVec 24) (rawNow : Int) (seed : BitVec 23) :
    nextState (some (lastTs, lastCnt)) rawNow seed = .error .timestampExhausted ↔
      (rawNow ≤ (maxTs.toNat : Int) ∧ lastTs = maxTs ∧ lastCnt = maxCnt) := by
  unfold nextState
  constructor
  · intro h
    by_cases h1 : rawNow > (maxTs.toNat : Int)
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      dsimp only at h
      let now48 : BitVec 48 := BitVec.ofNat 48 (if rawNow < 0 then 0 else rawNow.toNat)
      by_cases h2 : now48 > lastTs
      · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h
        by_cases h3 : lastCnt < maxCnt
        · rw [if_pos h3] at h; cases h
        · rw [if_neg h3] at h
          by_cases h4 : lastTs = maxTs
          · refine ⟨by omega, h4, ?_⟩
            unfold maxCnt at h3 ⊢
            revert h3
            bv_decide
          · rw [if_neg h4] at h; cases h
  · rintro ⟨hle, rfl, rfl⟩
    have hnotgt : ¬ (rawNow > (maxTs.toNat : Int)) := by omega
    rw [if_neg hnotgt]
    dsimp only
    have hle48 : ¬ (BitVec.ofNat 48 (if rawNow < 0 then 0 else rawNow.toNat) > maxTs) := by
      unfold maxTs
      bv_decide
    rw [if_neg hle48]
    have hnotlt : ¬ (maxCnt < maxCnt) := by bv_decide
    rw [if_neg hnotlt, if_pos rfl]

/-- Theorem 11 (End-to-End Composition): Any two consecutive UUIDs generated from a valid
    transition satisfy strict unsigned 128-bit ordering for ALL clocks, seeds, and random bits. -/
theorem transition_implies_strict_uuid_order
    (lastTs : BitVec 48) (lastCnt : BitVec 24) (rawNow : Int) (seed : BitVec 23)
    (nextTs : BitVec 48) (nextCnt : BitVec 24) (r₁ r₂ : BitVec 50)
    (hok : nextState (some (lastTs, lastCnt)) rawNow seed = .ok (nextTs, nextCnt)) :
    packUuid lastTs lastCnt r₁ < packUuid nextTs nextCnt r₂ :=
  pack_order_preserving lastTs nextTs lastCnt nextCnt r₁ r₂
    (nextState_strictly_monotonic lastTs lastCnt rawNow seed nextTs nextCnt hok)

/-- Theorem 12: Every 23-bit guard-bit-0 counter seed guarantees at least 8,388,609 IDs
    at that logical millisecond before counter rollover. -/
theorem seed_capacity_at_least_8388609 (seed : BitVec 23) :
    2 ^ 24 - seed.toNat ≥ 8388609 := by
  have h := seed.isLt
  omega

/-! ## Part 4: Lowercase ASCII Hex Nibble Encoding

    Note: proves validity and round-trip invertibility of the 4-bit nibble-to-lowercase-ASCII
    mapping (on valid generated digits). Full 36-byte SWAR 5-store formatting layout and
    hyphen positions are verified by deterministic golden-vector tests in Java. -/

/-- Exact lowercase ASCII byte for a 4-bit nibble. -/
def hexNibble (n : BitVec 4) : BitVec 8 :=
  if n < 10#4 then
    n.zeroExtend 8 + 48#8
  else
    n.zeroExtend 8 + 87#8

/-- Strict lowercase ASCII hex digit predicate (`'0'..'9'` or `'a'..'f'`). -/
def isLowerHexAscii (c : BitVec 8) : Prop :=
  (48#8 ≤ c ∧ c ≤ 57#8) ∨ (97#8 ≤ c ∧ c ≤ 102#8)

/-- Exact inverse nibble parser matching `UuidV7Order.parseHex`. -/
def parseHexNibble (c : BitVec 8) : BitVec 4 :=
  if c ≤ 57#8 then
    (c - 48#8).truncate 4
  else
    (c - 87#8).truncate 4

/-- Theorem 13: Every 4-bit nibble encodes to a valid lowercase ASCII hex byte and round-trips. -/
theorem hex_nibble_valid_and_roundtrip (n : BitVec 4) :
    isLowerHexAscii (hexNibble n) ∧ parseHexNibble (hexNibble n) = n := by
  unfold isLowerHexAscii hexNibble parseHexNibble
  bv_decide

end UuidV7
