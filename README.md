# Permanental dominance for permutation subgroups in rank at most four and for cubic block permanents

Companion code, zero-float Python standard-library verification certificates, generated metrics and tables, publication figures, and modular LaTeX manuscript source for **Permanental dominance for permutation subgroups in rank at most four and for cubic block permanents** by David H. Silver.

- GitHub repository: https://github.com/silverdavi/lieb-rank4-cubic-marcus
- Zenodo archive: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25754570.svg)](https://doi.org/10.5281/zenodo.25754570)

## Main theorems

1. **Theorem 1 (rank at most four, all subgroups).** For every integer `n >= 1`, every subgroup `H <= S_n`, every irreducible character `chi` of `H`, and every complex Hermitian PSD matrix `A` with `rank(A) <= 4`, `Q_H^chi(A) <= per(A)`.
   - **Corollary 1:** `Q_H^chi(B + D) <= per(B + D)` for `rank(B) <= 4` and any entrywise nonnegative diagonal matrix `D >= 0` (arbitrary total rank, all `H <= S_n`).
   - **Corollary 2:** `per_b(per_a(A_{ij})) <= per_{ab}(A)` for `A = B + diag(Q_1, ..., Q_b)` with `rank(B) <= 4` and arbitrary-rank PSD blocks `Q_i`.
2. **Theorem 2 (linear-rank cubic Marcus and wreath sectors).** For `3b x 3b` complex Hermitian PSD `A` partitioned into `3 x 3` blocks with unrestricted internal block geometry and `M_A = [per_3(A_{ij})]`:
   - **(a)** `rank(A) <= (313/500) b => per_{3b}(A) >= exp(b/1250) per_b(M_A)`.
   - **(b)** `rank(A) <= (29/50) b => per_{3b}(A) >= exp(b/500) per_b(|M_A|)`.
   - **(c)** Wreath sector `(b, 0, 0)` passes for `rank(A) <= (313/500) b`; all subgroups `H <= S_3 wr S_b` and all irreducible characters pass for `rank(A) <= (9/25) b`.
3. **Theorem 3 (strong modulus through six blocks).** For every `b <= 6` and every complex Hermitian PSD `A` of size `3b x 3b` (arbitrary rank, unrestricted internal blocks), `per_b(|M_A|) <= per_{3b}(A)`. For `b = 7`, signed dominance passes for `max_{i != j} |(M_A)_{ij}| <= 9/20` and on `[9/25, 1/2]`.
4. **Proposition 4 (all-rank spectral regimes).** Strong modulus cubic Marcus follows from `sum_i Pi_i <= (43/15) I` or 2-core support spectral radius `rho(S[K]) <= 1`; general-subgroup dominance (and permanent-on-top) follows from `delta(R) = max_i sum_{j != i} |R_{ij}| <= 1/2`.

Self-contained zero-float certificates also cover all subgroups and characters through `S_6` and all transitive subgroups of `S_7`, removing external `S_7` reliance from the Theorem 1 base (paired with an elementary intransitive removal lemma).

## Reproduce everything

The entire `verification/` suite uses the Python 3.11+ standard library only (zero floating point, zero NumPy/SciPy, single-threaded). Optional packages for regenerating `figures/` are listed in `requirements.txt`.

```sh
./run_all.sh          # full zero-float replay, metrics, figures, audits, and PDFs
FAST=1 ./run_all.sh   # reuse recorded logs in data/
```

To run only the zero-float verification suite directly:

```sh
sh verification/replay_all.sh
```

## Layout

| Path | Contents |
|---|---|
| `CLAIM.md` | Theorem statements, figure slate, and three-layer verification boundary |
| `verification/ast_audit.py` | AST zero-float scanner and 5 negative tamper controls |
| `verification/rank4/` | Theorem 1 and Corollaries 1 and 2 certificate suite |
| `verification/cubic/` | Zero-float verifiers for Theorems 2 and 3 and Proposition 4 |
| `verification/small_orders/` | Self-contained `n <= 5`, `n <= 6`, and transitive `S_7` base certificates |
| `data/` | Recorded replay logs, verifier JSON outputs, and unified `metrics.json` |
| `analysis/` | Metrics exporter, shared figure style, plotter, colour-vision check, source and build audits |
| `figures/` | Publication PDFs, 300-dpi PNGs, and `FIGURE_GUIDE.md` |
| `paper_source/` | Modular LaTeX source (`main.tex`, `main_anon.tex`, `sections/`, `tables/`, `numbers.tex`, `references.bib`) |
| `cover_letter.tex` | One-page submission letter embedding Figure 3 |
| `SHA256SUMS` | SHA-256 manifest of release files |

## Verification scope

See `CLAIM.md` and Section 7 of the manuscript for the exact separation between directly replayed zero-float certificates, analytic proofs in the manuscript, and cited external theorems.

## Citation and license

Released under the MIT License (`LICENSE`). Citation metadata is in `CITATION.cff` and `.zenodo.json`.
