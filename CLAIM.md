# Claim and verification ledger

## Load-bearing claims

1. **Theorem 1 (generalized Lieb in complex rank at most four).**
   For every integer `n >= 1`, every permutation subgroup `H <= S_n`, every irreducible character `chi` of `H`, and every complex Hermitian positive semidefinite matrix `A` of size `n x n` with `rank(A) <= 4`,
   `Q_H^chi(A) := (1 / chi(1)) sum_{g in H} chi(g) prod_{i=1}^n A_{i, g(i)} <= per(A)`.
   - **Corollary 1 (nonnegative diagonal extension).** For every `B >= 0` with `rank(B) <= 4` and every entrywise nonnegative diagonal matrix `D >= 0`, `Q_H^chi(B + D) <= per(B + D)` for every `H <= S_n` and every character `chi`.
   - **Corollary 2 (private-PSD wreath extension).** For every `a, b >= 1`, every `B >= 0` of size `ab x ab` with `rank(B) <= 4`, and arbitrary-rank PSD blocks `Q_1, ..., Q_b` of size `a x a`, `A = B + diag(Q_1, ..., Q_b)` satisfies `per_b(per_a(A_{ij})) <= per_{ab}(A)`.

2. **Theorem 2 (linear-rank cubic Marcus and wreath bounds).**
   For every integer `b >= 1` and every complex Hermitian positive semidefinite matrix `A` of size `3b x 3b` partitioned into `3 x 3` blocks `A_{ij}`, let `M_A` be the `b x b` matrix with entries `(M_A)_{ij} = per_3(A_{ij})` and let `|M_A|` be its entrywise modulus.
   - **(a) Signed cubic Marcus.** If `rank(A) <= (313/500) b`, then `per_{3b}(A) >= exp(b/1250) per_b(M_A)`.
   - **(b) Strong modulus cubic Marcus.** If `rank(A) <= (29/50) b`, then `per_{3b}(A) >= exp(b/500) per_b(|M_A|)`.
   - **(c) Wreath character sectors.** For `H = S_3 wr G` with base-trivial character (sector `(b, 0, 0)`), `Q_H^chi(A) <= per_{3b}(A)` whenever `rank(A) <= (313/500) b`; for every subgroup `H <= S_3 wr S_b` and every irreducible character `chi` of `H`, `Q_H^chi(A) <= per_{3b}(A)` whenever `rank(A) <= (9/25) b`.

3. **Theorem 3 (strong modulus cubic Marcus through six blocks).**
   For every `b <= 6` and every complex Hermitian positive semidefinite matrix `A` of size `3b x 3b` (with unrestricted rank and unrestricted internal `3 x 3` blocks), `per_b(|M_A|) <= per_{3b}(A)`. For `b = 7`, the signed inequality `per_7(M_A) <= per_{21}(A)` holds whenever `max_{i != j} |(M_A)_{ij}| <= 9/20` (and on the band `9/25 <= |(M_A)_{ij}| <= 1/2`).

4. **Proposition 4 (all-rank spectral regimes).**
   - Let `Pi_i` be the orthogonal projection onto the symmetric cube span of block `i`. If `sum_i Pi_i <= (43/15) I`, then `per_b(|M_A|) <= per_{3b}(A)` for all `b >= 1`.
   - If the support graph spectral radius satisfies `rho(S[K]) <= 1` on the 2-core, then `per_b(|M_A|) <= per_{3b}(A)`.
   - For any complex Hermitian PSD matrix `A` with correlation matrix `R_{ij} = A_{ij} / sqrt(A_{ii} A_{jj})`, if `delta(R) := max_i sum_{j != i} |R_{ij}| <= 1/2`, then `Q_H^chi(A) <= per(A)` for every `H <= S_n` and every `chi` (including permanent-on-top on that set).

## Figure slate (one claim per figure)

1. `figures/fig1_closure_architecture`: degree-by-degree closure of Theorem 1 across `n >= 1` and counts of all `11,506` terminal intransitive configurations in degrees `10` through `32`.
2. `figures/fig2_rank4_margins`: exact zero-float ratio-to-permanent upper bounds (ppm) across certified Theorem 1 transitive families, `DIAG(8,2)`, `PRIM(5..12,2)`, and Corollary 1 and 2 witnesses.
3. `figures/fig3_cubic_rank_regime`: `(b, rank(A))` regime map comparing Theorems 1, 2, and 3 against prior public bounds (also embedded in `cover_letter.tex`).
4. `figures/fig4_cubic_certificates`: exact zero-float certificate margins and cover sizes for Theorems 2 and 3 and Proposition 4.

## Verification boundary (strict separation)

1. **Directly replayed zero-float certificates (`verification/replay_all.sh`).**
   Python 3.11 standard-library integer and `fractions.Fraction` arithmetic (`-I -S -B`, single-threaded), AST-audited by `verification/ast_audit.py`. Covers the Theorem 1 rank-4 suite (including the `310,369`-box outer-modulus cover, all `11,506` terminal intransitive configurations, `DIAG(8,2)`, `PRIM(5..12,2)`, and exact `Q(i, omega)` witnesses for Corollaries 1 and 2), the Theorem 2(a) `313b/500` certificate (`114,456` packet nodes, margin `5317/6250000`), the Theorem 2(b) `29b/50` certificate (`4,097` terminal rectangles in two independent coordinate systems, floor `2000133913 / 10^12`), the Theorem 3 `b <= 6` vertex cover (`5,092` full / `5,066` minimal vertices, `12,966,778` pairs) and `b = 7` Bernstein checks, the Theorem 2(c) and Proposition 4 rational certificates, the self-contained small-order base certificates for `n <= 5`, `n <= 6`, and transitive `n = 7` (replacing McBee for `n <= 7` together with the elementary intransitive removal lemma), and negative controls (`3I_3 - J_3`, `POT-5`, and nonsplit cubic `C4`).
2. **Proved analytically in the manuscript.**
   Minimal-counterexample reductions, operator removal and quotient lemmas, the Gaussian/entropy and optical-row derivations for Theorem 2, the 4-block and convex-hull/ray dominance arguments for Theorem 3, the spectral derivations for Proposition 4, the elementary intransitive removal lemma for `n = 7`, and the `n = 8, 9` all-rank base and `n >= 33` tail dynamic-programming boundary in Theorem 1.
3. **External theorems cited (no Chollet dependency, no Peng-Wu dependency).**
   Classical results: Lieb (1966), Schur (1918), Marcus (1965), Bregman (1973), Pate (1998), Maroti (2002), Carlen-Lieb-Loss (2006), Shchesnovich (2016), Wanless (2022). Recent preprints cited for Theorem 1 base/context: Lavi (`2611.00429v1`, permanent-on-top through order 4) and optionally Sra (`arXiv:2612.21528`, ordinary `S_m` immanants for `m >= 14`). Prior results cited strictly in Related Work (not claimed as new discoveries): McBee (`2611.01309v1`, `2612.01250v1`), Tubbenhauer (`arXiv:2611.22058`), Petkov (`2612.01617v1`, `2612.01706`, `2612.01991v1`), Prabha-Pattekar (`arXiv:2612.27459`), Kunisky (`2612.02081v1`), Huang (`2612.02127v1`), Zhang (`arXiv:2612.07595`), and Peng-Wu Zenodo records (`25216165`/`25305321`, `25250521`, `25301766`, `25438560`).

## Explicitly excluded from claims

- Ordinary `S_n` immanants for all `n` (covered by Sra, Kunisky, and Huang).
- Finite-order subgroup classifications `n <= 7` as standalone discoveries (covered by McBee and Yi Yu; included here solely as an internal base removing McBee from Theorem 1).
- Unrestricted Schatten-`p` dominance thresholds (prior public claims on AIRR.Science and Evidence Press).
- Unrestricted cubic Marcus for `b >= 7` and unrestricted generalized Lieb for `rank(A) >= 5` remain open.
