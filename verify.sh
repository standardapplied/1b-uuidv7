#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

mvn -q compile

java --add-modules jdk.incubator.vector \
  -cp target/classes \
  com.standardapplied.uuidv7.verifier.VerifierMain "$@"
