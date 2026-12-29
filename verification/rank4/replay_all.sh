#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1 RAYON_NUM_THREADS=1 LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=${PYTHON:-python3}
echo "=== Stage 1: cert/replay.sh ==="
PYTHON="$PY" sh ./replay.sh
echo "=== Stage 2: cert/diag82_prim_and_diag_lift.py ==="
"$PY" -u -B -S diag82_prim_and_diag_lift.py
echo "=== ALL_PASS ==="
