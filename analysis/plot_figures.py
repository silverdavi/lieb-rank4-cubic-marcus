#!/usr/bin/env python3
"""Generate all four publication figures (PDF + 300-dpi PNG) from data/metrics.json."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs


def plot_fig1(m: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.8, 2.7), gridspec_kw={"width_ratios": [1.0, 1.35]})
    fig.subplots_adjust(wspace=0.34, bottom=0.22)

    # Panel a: degree-by-degree closure bar timeline.
    spans = [
        ("Base\n(all ranks)", 1, 9, fs.BLUE),
        ("Finite window\n(M = 0)", 10, 32, fs.TERRACOTTA),
        ("Tail DP\n(analytic >= 62)", 33, 66, fs.GOLD),
    ]
    for idx, (label, lo, hi, color) in enumerate(spans):
        ax1.barh(idx, hi - lo + 1, left=lo - 0.5, height=0.52, color=color, edgecolor=fs.INK, linewidth=0.5)
        ax1.text(hi + 1.2, idx, f"n = {lo}..{hi}" if hi < 66 else f"n >= {lo}", va="center", ha="left", fontsize=7.2, color=fs.INK)
    ax1.set_yticks([0, 1, 2])
    ax1.set_yticklabels([s[0] for s in spans])
    ax1.set_xlim(0, 86)
    ax1.set_xlabel("Matrix order n")
    ax1.invert_yaxis()
    fs.panel_label(ax1, "a", x=-0.26, y=1.05)

    # Panel b: exact counts of 11,506 terminal intransitive configurations (n = 10..32).
    by_deg = m["rank4"]["intransitive"]["by_degree"]
    degs = sorted(int(k) for k in by_deg)
    counts = [by_deg[str(d)] for d in degs]
    ax2.bar(degs, counts, width=0.72, color=fs.TERRACOTTA, edgecolor="none", label="Terminal configs (11,506 total)")
    ax2.annotate(
        f"n = 32: {by_deg['32']:,}",
        xy=(32, by_deg["32"]),
        xytext=(24.2, by_deg["32"] * 0.90),
        arrowprops=dict(arrowstyle="-", color=fs.INK, lw=0.6),
        fontsize=7.2,
        color=fs.INK,
    )
    ax2.annotate(
        f"n = 10: {by_deg['10']}",
        xy=(10, by_deg["10"]),
        xytext=(10.5, 420),
        arrowprops=dict(arrowstyle="-", color=fs.INK, lw=0.6),
        fontsize=7.2,
        color=fs.INK,
    )
    ax2.set_xlabel("Matrix order n")
    ax2.set_ylabel("Terminal configurations")
    ax2.set_xlim(9, 33)
    ax2.set_ylim(0, max(counts) * 1.14)
    ax2.set_xticks([10, 15, 20, 25, 30, 32])
    fs.panel_label(ax2, "b", x=-0.16, y=1.05)

    fs.save_fig(fig, "fig1_closure_architecture")


def plot_fig2(m: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.8, 2.9), gridspec_kw={"width_ratios": [1.3, 1.0]})
    fig.subplots_adjust(wspace=0.48, bottom=0.22)

    c = m["rank4"]["certificates"]
    labels = [
        "DIAG(8,2) BM",
        "7-pair ext.",
        "DIAG(8,2) CS",
        "S(2,6), d<=1",
        "S(3,4) nonzero",
        "S(2,7), d<=4",
        "S(3,5) |E|<=2",
        "PRIM(6,2) worst",
    ]
    vals = [
        c["diag82_bregman_ppm"],
        c["binary_7_ext_ppm"],
        c["diag82_cs_ppm"],
        c["binary_6_d1_ppm"],
        c["s34_nonzero_ppm"],
        c["binary_7_d4_ppm"],
        c["s35_nonzero_ppm"],
        c["prim_worst_ppm"],
    ]
    y = np.arange(len(labels))
    ax1.barh(y, [v / 1000.0 for v in vals], height=0.62, color=fs.TERRACOTTA, edgecolor="none")
    ax1.axvline(1000.0, color=fs.DARK_UMBER, linestyle="--", linewidth=0.9, label="Validity limit (1,000k ppm)")
    for yi, v in zip(y, vals):
        if v > 500000:
            ax1.text(v / 1000.0 - 16.0, yi, f"{v:,}", va="center", ha="right", fontsize=6.4, color="white", fontweight="bold")
        else:
            ax1.text(v / 1000.0 + 14.0, yi, f"{v:,}", va="center", ha="left", fontsize=6.4, color=fs.INK)
    ax1.set_yticks(y)
    ax1.set_yticklabels(labels)
    ax1.set_xlim(0, 1230)
    ax1.set_xlabel("Upper bound (10^3 ppm)")
    ax1.invert_yaxis()
    fs.panel_label(ax1, "a", x=-0.34, y=1.05)

    cor1 = m["rank4"]["corollaries"]["cor1"]
    cor2 = m["rank4"]["corollaries"]["cor2"]
    clabels = [
        "Cor. 1: D4 (n=6)",
        "Cor. 1: S5 (3,2)",
        "Cor. 1: S3xC2D4",
        "Cor. 2: signed",
        "Cor. 2: modulus",
    ]
    cvals = [
        cor1[0]["ratio_float"],
        cor1[1]["ratio_float"],
        cor1[2]["ratio_float"],
        cor2["signed_ratio_float"],
        cor2["modulus_ratio_hi_float"],
    ]
    ccols = [fs.BLUE, fs.BLUE, fs.BLUE, fs.GOLD, fs.GOLD]
    yc = np.arange(len(clabels))
    ax2.barh(yc, cvals, height=0.58, color=ccols, edgecolor="none")
    ax2.axvline(1.0, color=fs.DARK_UMBER, linestyle="--", linewidth=0.9)
    for yi, v in zip(yc, cvals):
        ax2.text(v + 0.025, yi, f"{v:.4f}", va="center", ha="left", fontsize=6.8, color=fs.INK)
    ax2.set_yticks(yc)
    ax2.set_yticklabels(clabels)
    ax2.set_xlim(0, 1.18)
    ax2.set_xlabel("Normalized ratio to per(A)")
    ax2.invert_yaxis()
    fs.panel_label(ax2, "b", x=-0.36, y=1.05)

    fs.save_fig(fig, "fig2_rank4_margins")


def plot_fig3(m: dict) -> None:
    fig, ax = plt.subplots(figsize=(5.6, 3.45))
    fig.subplots_adjust(bottom=0.26)

    b = np.linspace(1, 30, 300)
    r_signed = (313.0 / 500.0) * b
    r_mod = (29.0 / 50.0) * b
    r_wreath = (9.0 / 25.0) * b
    r_prior = 0.25 * b

    ax.fill_between(b, 0, r_signed, color=fs.PALE, alpha=0.55, zorder=0, label="Certified by Theorem 1, 2, or 3")
    ax.fill_between([1, 6], 0, [20, 20], color=fs.BLUE, alpha=0.18, zorder=0)
    ax.plot(b, r_signed, color=fs.TERRACOTTA, linewidth=2.0, label="Thm. 2(a): signed, 313b/500 = 0.626b")
    ax.plot(b, r_mod, color=fs.BLUE, linewidth=1.8, linestyle="--", label="Thm. 2(b): modulus, 29b/50 = 0.580b")
    ax.plot(b, r_wreath, color=fs.GOLD, linewidth=1.6, linestyle="-.", label="Thm. 2(c): all H <= S3 wr Sb, 9b/25 = 0.360b")
    ax.plot(b, r_prior, color=fs.GREY, linewidth=1.2, linestyle=":", label="Prior linear: b/4 (Peng-Wu)")
    ax.plot([6, 6], [0, 20], color=fs.BLUE, linewidth=1.1, linestyle="-")
    ax.plot([1, 30], [4, 4], color=fs.DARK_UMBER, linewidth=1.1, linestyle="-", label="Thm. 1: all H <= Sn, rank <= 4")
    ax.scatter([6], [4], color=fs.DARK_UMBER, s=18, zorder=4)

    ax.text(3.5, 16.6, "Thm. 3\nb <= 6\nmod.", fontsize=7.0, color=fs.BLUE, ha="center", va="center", fontweight="bold")
    ax.text(28.2, 18.8, "313b/500", fontsize=7.0, color=fs.TERRACOTTA, ha="right", va="bottom")
    ax.text(29.2, 14.9, "29b/50", fontsize=7.0, color=fs.BLUE, ha="right", va="top")
    ax.text(28.5, 11.1, "9b/25", fontsize=7.0, color=fs.GOLD, ha="right", va="bottom")
    ax.text(28.5, 6.2, "b/4", fontsize=7.0, color=fs.GREY, ha="right", va="top")
    ax.text(23.5, 2.7, "Rank <= 4 (all subgroups)", fontsize=6.8, color=fs.DARK_UMBER, ha="center")

    ax.set_xlim(1, 30)
    ax.set_ylim(0, 20)
    ax.set_xlabel("Number of 3 x 3 blocks (b)")
    ax.set_ylabel("Matrix rank (r)")
    ax.set_xticks([1, 6, 10, 15, 20, 25, 30])
    ax.set_yticks([0, 4, 8, 12, 16, 20])
    ax.legend(loc="upper center", bbox_to_anchor=(0.48, -0.17), ncol=2, frameon=False, handlelength=2.4)

    fs.save_fig(fig, "fig3_cubic_rank_regime")


def plot_fig4(m: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.8, 2.75), gridspec_kw={"width_ratios": [1.05, 1.25]})
    fig.subplots_adjust(wspace=0.45, bottom=0.22)

    # Panel a: exact certified margin vs requirement for Theorem 2.
    t2 = m["cubic"]["linear_rank"]
    labels_a = [
        "Thm. 2(a)\n313b/500",
        "Thm. 2(b)\n29b/50 (u)",
        "Thm. 2(b)\n29b/50 (1-u)",
        "Thm. 2(c)\n(b,0,0)",
    ]
    req_vals = [800.0, 2000.0, 2000.0, 840.0]
    cert_vals = [
        t2["signed_gap_ppm"],
        t2["modulus_primary_floor_1e12"] / 1e6,
        t2["modulus_alt_floor_1e12"] / 1e6,
        t2["signed_gap_ppm"],
    ]
    x = np.arange(len(labels_a))
    w = 0.34
    ax1.bar(x - w / 2, req_vals, width=w, color=fs.GREY, label="Required / cap")
    ax1.bar(x + w / 2, cert_vals, width=w, color=fs.TERRACOTTA, label="Certified value")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels_a, fontsize=6.8)
    ax1.set_ylabel("Log margin per block (10^-6)")
    ax1.set_ylim(0, 2400)
    ax1.legend(loc="upper center", bbox_to_anchor=(0.5, -0.22), ncol=2, frameon=False)
    fs.panel_label(ax1, "a", x=-0.18, y=1.05)

    # Panel b: Proposition 4(a) polytope bounds (validity limit = 1.0).
    p4 = m["spectral"]["polytope_bounds_1e7"]
    plabels = ["Triangle", "5-set", "Odd >= 7", "Vertex"]
    pvals = [
        p4["triangle"] / 1e7,
        p4["five_set"] / 1e7,
        p4["odd_ge7"] / 1e7,
        p4["vertex"] / 1e7,
    ]
    yp = np.arange(len(plabels))
    ax2.barh(yp, pvals, height=0.56, color=fs.BLUE, edgecolor="none")
    ax2.axvline(1.0, color=fs.DARK_UMBER, linestyle="--", linewidth=0.9)
    for yi, v in zip(yp, pvals):
        if v > 0.80:
            ax2.text(v - 0.02, yi, f"{v:.4f}", va="center", ha="right", fontsize=7.0, color="white", fontweight="bold")
        else:
            ax2.text(v + 0.02, yi, f"{v:.4f}", va="center", ha="left", fontsize=7.0, color=fs.INK)
    ax2.set_yticks(yp)
    ax2.set_yticklabels(plabels)
    ax2.set_xlim(0, 1.18)
    ax2.set_xlabel("Prop. 4(a) constraint upper bound (limit = 1)")
    ax2.invert_yaxis()
    fs.panel_label(ax2, "b", x=-0.24, y=1.05)

    fs.save_fig(fig, "fig4_cubic_certificates")


def main() -> None:
    fs.apply_style()
    metrics = json.loads(fs.METRICS.read_text(encoding="utf-8"))
    plot_fig1(metrics)
    plot_fig2(metrics)
    plot_fig3(metrics)
    plot_fig4(metrics)
    print("PLOTS_OK 4 figures (PDF + 300-dpi PNG)")


if __name__ == "__main__":
    main()
