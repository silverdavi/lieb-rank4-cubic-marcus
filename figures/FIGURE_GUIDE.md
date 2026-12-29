# Figure guide

Palette and layout for the four figures of this paper. All colours and matplotlib defaults live in `analysis/figstyle.py`. No plot script sets inline hex colours or `rcParams`.

## Palette (warm archival)

| Token | Hex | Meaning |
|---|---|---|
| `TERRACOTTA` | `#B4502F` | Primary new theorem series (Theorem 1 bounds, Theorem 2(a) signed cubic, headline margins) |
| `BLUE` | `#3F6679` | Secondary certified series (Theorem 2(b) strong modulus, Theorem 3, certified comparisons) |
| `GOLD` | `#CBA13C` | Tertiary certified series (wreath sectors, Proposition 4 regimes, Corollary witnesses) |
| `DARK_UMBER` | `#3A1A12` | Validity threshold accent (`1.0` ratio or `1,000,000` ppm limit) |
| `GREY` | `#6B5E50` | Prior public bounds and secondary annotations |
| `PALE` | `#E4DCD0` | Open regime fill |
| `INK` | `#241E18` | Axis lines and text |

`analysis/colorcheck.py` simulates deuteranopia and protanopia and fails the build if any meeting pair falls below CIELAB distance `12`.

## Figures

| File | Script | Claim |
|---|---|---|
| `fig1_closure_architecture` | `analysis/plot_figures.py` | Theorem 1 closes all `n >= 1` via the all-rank base (`n <= 9`), `11,506` terminal intransitive configurations (`10 <= n <= 32`), and the tail DP (`n >= 33`) |
| `fig2_rank4_margins` | `analysis/plot_figures.py` | Every certified Theorem 1 transitive family, `DIAG(8,2)`, `PRIM(5..12,2)`, and Corollary 1 and 2 witness lies strictly below the `1,000,000` ppm limit |
| `fig3_cubic_rank_regime` | `analysis/plot_figures.py` | In the `(b, rank(A))` plane, Theorems 1, 2, and 3 cover rank up to `313b/500` (signed), `29b/50` (modulus), `9b/25` (all wreath subgroups), and all ranks for `b <= 6` (modulus), exceeding prior unrestricted-block thresholds |
| `fig4_cubic_certificates` | `analysis/plot_figures.py` | Exact zero-float certificate margins for Theorems 2 and 3 and Proposition 4 clear their required thresholds with strictly positive slack |
