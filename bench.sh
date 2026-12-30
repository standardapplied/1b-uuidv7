#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

ENTRY="baseline"
if [[ $# -ge 1 && "$1" != --* ]]; then
  ENTRY="$1"
  shift
fi

echo "Step 1/2: Running full verification gauntlet (bytecode allowlist + isolated child JVM) for '${ENTRY}'..."
./verify.sh "$ENTRY"

echo ""
echo "Step 2/2: Running reproducible benchmark harness with in-bench validation for '${ENTRY}'..."
java --add-modules jdk.incubator.vector \
  -Xms1g -Xmx1g -XX:+AlwaysPreTouch \
  -cp target/classes \
  com.standardapplied.uuidv7.bench.BenchMain "$ENTRY" "$@"
