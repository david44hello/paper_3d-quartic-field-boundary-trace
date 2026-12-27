#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Build the solution and check the three comparison declarations.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ "${1-}" == --test ]]; then
  test -s comparator.json
  test -s PrintAxioms.lean
  test "$(grep -c '^theorem ' RegistryChallenge.lean)" -eq 3
  exit
fi
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
lake build QuarticField
lake env lean PrintAxioms.lean
lake comparator --config comparator.json
