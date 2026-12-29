#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 RAYON_NUM_THREADS=1 LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1

PY="${PYTHON:-$(command -v python3.11 || command -v python3)}"
PLOT_PY="${PLOT_PYTHON:-$PY}"

if [ "${FAST:-0}" != "1" ]; then
  echo "==> [1/5] Zero-float verification suite (verification/replay_all.sh)"
  PYTHON="$PY" sh verification/replay_all.sh
else
  echo "==> [1/5] FAST=1: reusing existing verification logs in data/"
fi

echo "==> [2/5] Export data/metrics.json, paper_source/numbers.tex, and booktabs tables"
"$PY" -B analysis/export_metrics.py

echo "==> [3/5] Generate figures (PDF + 300-dpi PNG) and run colour-vision check"
if "$PLOT_PY" -c "import matplotlib, numpy" >/dev/null 2>&1; then
  "$PLOT_PY" -B analysis/plot_figures.py
  "$PLOT_PY" -B analysis/colorcheck.py
else
  echo "Note: matplotlib/numpy not found in $PLOT_PY; keeping existing figures/."
fi

echo "==> [4/5] Source audit"
"$PY" -B analysis/audit_source.py

echo "==> [5/5] Compile LaTeX manuscripts and run build audit"
if command -v latexmk >/dev/null 2>&1; then
  (
    cd paper_source
    latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex >/dev/null
    latexmk -pdf -interaction=nonstopmode -halt-on-error main_anon.tex >/dev/null
  )
  latexmk -pdf -interaction=nonstopmode -halt-on-error cover_letter.tex >/dev/null
  "$PY" -B analysis/audit_build.py
else
  echo "Note: latexmk not found; skipping PDF build."
fi

echo "Done."
