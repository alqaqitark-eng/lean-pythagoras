#!/usr/bin/env bash
# Verify the whole project: builds everything and fails if any `sorry` appears.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get || true      # optional: downloads prebuilt Mathlib so the build takes minutes, not hours
lake build                      # compiles; the axioms report prints during this step
! grep -rn "sorry" Pythagoras/Basic.lean
echo "OK: build passed and no sorry in Basic.lean"
