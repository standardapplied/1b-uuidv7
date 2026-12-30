#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOOLS_DIR="$ROOT_DIR/.tools"
TLA_JAR="$TOOLS_DIR/tla2tools.jar"
TLA_VERSION="v1.8.0"
TLA_SHA256="660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8"
TLA_URL="https://github.com/tlaplus/tlaplus/releases/download/${TLA_VERSION}/tla2tools.jar"

verify_sha256() {
  local file="$1"
  local actual
  actual="$(sha256sum "$file" | awk '{print $1}')"
  if [[ "$actual" != "$TLA_SHA256" ]]; then
    echo "ERROR: SHA-256 mismatch for ${file}!" >&2
    echo "  expected: ${TLA_SHA256}" >&2
    echo "  actual:   ${actual}" >&2
    return 1
  fi
}

mkdir -p "$TOOLS_DIR"
if [[ ! -f "$TLA_JAR" ]]; then
  echo "Downloading TLA+ tools (${TLA_VERSION}) to ${TLA_JAR}..."
  tmp_jar="$(mktemp "$TOOLS_DIR/tla2tools.jar.XXXXXX")"
  trap 'rm -f "$tmp_jar"' EXIT
  curl -fsSL "$TLA_URL" -o "$tmp_jar"
  verify_sha256 "$tmp_jar"
  mv "$tmp_jar" "$TLA_JAR"
  trap - EXIT
else
  verify_sha256 "$TLA_JAR"
fi

ACTIVE_METADIR=""
cleanup_metadir() {
  if [[ -n "$ACTIVE_METADIR" && -d "$ACTIVE_METADIR" ]]; then
    rm -rf "$ACTIVE_METADIR"
  fi
}
trap cleanup_metadir EXIT

run_tlc() {
  local spec="$1"
  local cfg="$2"
  echo "========================================================================"
  echo "TLC MODEL CHECK (deadlock checking ENABLED): $(basename "$spec") ($(basename "$cfg"))"
  echo "========================================================================"
  ACTIVE_METADIR="$(mktemp -d)"
  # Note: do NOT pass -deadlock; in TLC, -deadlock DISABLES deadlock checking!
  java -XX:+UseParallelGC -cp "$TLA_JAR" tlc2.TLC \
    -workers auto \
    -metadir "$ACTIVE_METADIR" \
    -config "$cfg" \
    "$spec"
  rm -rf "$ACTIVE_METADIR"
  ACTIVE_METADIR=""
}

if [[ $# -ge 1 ]]; then
  SPEC="$1"
  CFG="${2:-${SPEC%.tla}.cfg}"
  run_tlc "$SPEC" "$CFG"
else
  # Discover and check every .cfg in formal/ (baseline + any submitted TLA+ proofs)
  found=0
  while IFS= read -r cfg; do
    dir="$(dirname "$cfg")"
    # Match <Spec>.tla: prefer exact stem match, else single .tla in directory
    stem="${cfg%.cfg}.tla"
    if [[ -f "$stem" ]]; then
      spec="$stem"
    else
      spec="$(find "$dir" -maxdepth 1 -name '*.tla' | sort | head -n 1)"
    fi
    if [[ -z "$spec" || ! -f "$spec" ]]; then
      echo "ERROR: No .tla spec found for config $cfg" >&2
      exit 1
    fi
    run_tlc "$spec" "$cfg"
    found=$((found + 1))
  done < <(find "$ROOT_DIR/formal" -name '*.cfg' | sort)
  if [[ "$found" -eq 0 ]]; then
    echo "ERROR: No TLA+ .cfg files found under $ROOT_DIR/formal" >&2
    exit 1
  fi
  echo "ALL ${found} TLA+ CONFIGURATIONS PASSED WITH 0 ERRORS."
fi
