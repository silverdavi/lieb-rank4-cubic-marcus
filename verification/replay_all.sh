#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 RAYON_NUM_THREADS=1 LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1

PY="${PYTHON:-$(command -v python3.11 || command -v python3)}"
mkdir -p data

echo "=== [1/10] AST zero-float audit ==="
"$PY" -I -S -B verification/ast_audit.py > data/ast_audit.json

echo "=== [2/10] Theorem 1 & Corollaries 1-2 (rank-4 Lieb suite) ==="
PYTHON="$PY" sh verification/rank4/replay_all.sh > data/rank4_replay.log

echo "=== [3/10] Theorem 2(a) (linear-rank signed cubic Marcus, 313b/500) ==="
"$PY" -I -S -B verification/cubic/verify_linear_rank_signed.py > data/cubic_signed.json

echo "=== [4/10] Theorem 2(b) (linear-rank modulus cubic Marcus, 29b/50) ==="
"$PY" -I -S -B verification/cubic/verify_linear_rank_modulus.py > data/cubic_modulus_rank.json

echo "=== [5/10] Theorem 3 (strong modulus cubic Marcus, b <= 6, and b = 7 signed) ==="
"$PY" -I -S -B verification/cubic/verify_modulus_b6.py > data/cubic_modulus_b6.json

echo "=== [6/10] Theorem 2(c) sector (b,0,0), Proposition 4 2-core, and controls ==="
"$PY" -I -S -B verification/cubic/verify_wreath_and_2core.py > data/wreath_2core.json

echo "=== [7/10] Theorem 2(c) all H <= S_3 wr S_b at rank <= 9b/25 ==="
"$PY" -I -S -B verification/cubic/verify_wreath_all_subgroups.py > data/wreath_all.json

echo "=== [8/10] Proposition 4 spectral (43/15 I) and op-norm Lieb (1/2) ==="
"$PY" -I -S -B verification/cubic/verify_spectral_regimes.py > data/spectral_regimes.json

echo "=== [9/10] Self-contained small-order base (n <= 5 and n <= 6) ==="
"$PY" -I -S -B verification/small_orders/verify_n5.py > data/base_n5.json
"$PY" -I -S -B verification/small_orders/verify_n6.py > data/base_n6.json

echo "=== [10/10] Self-contained transitive S_7 base (7 classes, 54 pairs) ==="
"$PY" -I -S -B verification/small_orders/verify_n7_transitive.py > data/base_n7_trans.json

echo "ALL VERIFICATION MODULES PASSED."
