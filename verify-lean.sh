#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$ROOT_DIR/formal/lean"
EXPECTED_VERSION="4.16.0"

cd "$LEAN_DIR"

LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"
if [[ ! -x "$LEAN_BIN" ]]; then
  echo "ERROR: Lean 4 compiler not found. Install via elan (leanprover/lean4:v${EXPECTED_VERSION})." >&2
  exit 1
fi

ACTUAL_VERSION="$("$LEAN_BIN" --version)"
echo "========================================================================"
echo "LEAN 4 FULL-WIDTH PROOF CHECK (${ACTUAL_VERSION})"
echo "========================================================================"

if [[ "$ACTUAL_VERSION" != *"version ${EXPECTED_VERSION}"* ]]; then
  echo "ERROR: Expected Lean ${EXPECTED_VERSION}, got: ${ACTUAL_VERSION}" >&2
  exit 1
fi

# Concurrency-safe isolated build directory (never modifies repo working tree)
WORK_DIR="$(mktemp -d)"
cleanup() {
  rm -rf "$WORK_DIR"
}
trap cleanup EXIT

COMPILE_LOG="$WORK_DIR/compile.log"
"$LEAN_BIN" -o "$WORK_DIR/UuidV7Proof.olean" UuidV7Proof.lean > "$COMPILE_LOG" 2>&1
cat "$COMPILE_LOG"

# Reject any sorry warning anywhere in UuidV7Proof.lean (even outside the audited theorem list)
if grep -qi "uses 'sorry'" "$COMPILE_LOG"; then
  echo "ERROR: Lean reported 'sorry' in UuidV7Proof.lean!" >&2
  exit 1
fi

cat > "$WORK_DIR/axiom_check.lean" <<'EOF'
import UuidV7Proof
#print axioms UuidV7.extract_ts_exact
#print axioms UuidV7.extract_version_exact
#print axioms UuidV7.extract_variant_exact
#print axioms UuidV7.extract_cnt_exact
#print axioms UuidV7.extract_rand50_exact
#print axioms UuidV7.pair_lt_iff_u128_lt
#print axioms UuidV7.pack_order_preserving
#print axioms UuidV7.pack_injective_on_slot
#print axioms UuidV7.nextState_strictly_monotonic
#print axioms UuidV7.nextState_exhausted_iff
#print axioms UuidV7.transition_implies_strict_uuid_order
#print axioms UuidV7.seed_capacity_at_least_8388609
#print axioms UuidV7.hex_nibble_valid_and_roundtrip
EOF

AXIOM_OUT="$WORK_DIR/axioms.txt"
LEAN_PATH="$WORK_DIR" "$LEAN_BIN" "$WORK_DIR/axiom_check.lean" > "$AXIOM_OUT"
cat "$AXIOM_OUT"

if grep -q "sorryAx" "$AXIOM_OUT"; then
  echo "ERROR: Lean kernel reported sorryAx!" >&2
  exit 1
fi

python3 - "$AXIOM_OUT" <<'PY'
import re, sys
from pathlib import Path

expected_theorems = {
    "UuidV7.extract_ts_exact",
    "UuidV7.extract_version_exact",
    "UuidV7.extract_variant_exact",
    "UuidV7.extract_cnt_exact",
    "UuidV7.extract_rand50_exact",
    "UuidV7.pair_lt_iff_u128_lt",
    "UuidV7.pack_order_preserving",
    "UuidV7.pack_injective_on_slot",
    "UuidV7.nextState_strictly_monotonic",
    "UuidV7.nextState_exhausted_iff",
    "UuidV7.transition_implies_strict_uuid_order",
    "UuidV7.seed_capacity_at_least_8388609",
    "UuidV7.hex_nibble_valid_and_roundtrip",
}
# propext/Classical.choice/Quot.sound = Lean core axioms;
# Lean.ofReduceBool = compiler-assisted SAT certificate evaluation used by bv_decide.
allowed_axioms = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"}

text = Path(sys.argv[1]).read_text()
entries = re.findall(
    r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    text,
    flags=re.DOTALL,
)
found_theorems = set()
for name, ax_str in entries:
    found_theorems.add(name)
    axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
    bad = axioms - allowed_axioms
    if bad:
        sys.exit(f"Disallowed axioms in {name}: {bad}")

if found_theorems != expected_theorems:
    missing = expected_theorems - found_theorems
    extra = found_theorems - expected_theorems
    sys.exit(f"Theorem set mismatch: missing={missing}, extra={extra}")

print(
    f"LEAN 4 PROOF CHECK PASSED: {len(found_theorems)}/13 full-width theorems verified "
    "(zero sorryAx; axioms in {propext, Classical.choice, Quot.sound, Lean.ofReduceBool})."
)
PY
