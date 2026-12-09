#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/audit.py inputs
mkdir -p logs
# Requires locked dependency setup via lake exe cache get; never run lake update here.
python3 scripts/audit.py deps | tee logs/dependencies.txt
lake env lean --version | tee logs/lean-version.txt
git -C .lake/packages/mathlib rev-parse HEAD | tee logs/mathlib-commit.txt
cp lake-manifest.json logs/lake-manifest.json
lake env lean APNLean.lean 2>&1 | tee logs/lean.log
lake env lean SidonPeriodClassification.lean 2>&1 | tee logs/classification.log
lake build 2>&1 | tee logs/build.log
python3 scripts/audit.py deps
python3 scripts/audit.py live
