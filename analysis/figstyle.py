"""Shared warm archival plotting style and palette.

All figure scripts import palette tokens and save helpers from this module.
"""
from __future__ import annotations

from pathlib import Path
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
METRICS = ROOT / "data" / "metrics.json"
FIG_DIR = ROOT / "figures"

# Warm archival colourblind-safe palette (defined once here).
TERRACOTTA = "#B4502F"  # primary new bound or headline series
BLUE = "#3F6679"        # secondary certified bound or comparison
GOLD = "#CBA13C"        # tertiary certified family / modulus series
DARK_UMBER = "#3A1A12"  # limit / threshold accent
GREY = "#6B5E50"        # secondary annotations and prior bounds
INK = "#241E18"         # axis lines and labels
GRID = "#ECE4D8"        # subtle non-data ink (not drawn by default)
PALE = "#E4DCD0"        # muted fill for open / uncertified region

PALETTE_TOKENS = {
    "TERRACOTTA": TERRACOTTA,
    "BLUE": BLUE,
    "GOLD": GOLD,
    "DARK_UMBER": DARK_UMBER,
    "GREY": GREY,
    "PALE": PALE,
}


def apply_style() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica Neue", "TeX Gyre Heros", "Helvetica", "Arial", "DejaVu Sans"],
        "mathtext.fontset": "stixsans",
        "font.size": 8.5,
        "axes.labelsize": 8.5,
        "axes.titlesize": 9.0,
        "xtick.labelsize": 7.5,
        "ytick.labelsize": 7.5,
        "legend.fontsize": 7.5,
        "axes.edgecolor": INK,
        "axes.linewidth": 0.7,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.labelcolor": INK,
        "text.color": INK,
        "xtick.color": INK,
        "ytick.color": INK,
        "xtick.direction": "out",
        "ytick.direction": "out",
        "xtick.major.size": 3.0,
        "ytick.major.size": 3.0,
        "xtick.major.width": 0.65,
        "ytick.major.width": 0.65,
        "axes.grid": False,
        "legend.frameon": False,
        "figure.facecolor": "white",
        "axes.facecolor": "white",
        "savefig.facecolor": "white",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def panel_label(ax, letter: str, x: float = -0.14, y: float = 1.04) -> None:
    ax.text(
        x, y, letter,
        transform=ax.transAxes,
        fontweight="bold",
        fontsize=10.0,
        va="bottom",
        ha="left",
        color=INK,
    )


def save_fig(fig, stem: str) -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_DIR / f"{stem}.pdf", bbox_inches="tight", pad_inches=0.06)
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
