#!/usr/bin/env python3
"""Deuteranopia and protanopia CIELAB separation check for the shared palette."""
from __future__ import annotations

import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs

# Pairs that meet directly inside the same figure panel.
MEETING_PAIRS = [
    ("TERRACOTTA", "BLUE"),
    ("TERRACOTTA", "GOLD"),
    ("BLUE", "GOLD"),
    ("TERRACOTTA", "PALE"),
    ("BLUE", "PALE"),
    ("DARK_UMBER", "GOLD"),
    ("GREY", "TERRACOTTA"),
    ("GREY", "BLUE"),
]

# Brettel/Vienot sRGB linear simulation matrices for dichromacy.
DEUTAN = (
    (0.367322, 0.860646, -0.227968),
    (0.280085, 0.672501, 0.047413),
    (-0.011820, 0.042940, 0.968881),
)
PROTAN = (
    (0.152286, 1.052583, -0.204868),
    (0.114503, 0.786281, 0.099216),
    (-0.003882, -0.048116, 1.051998),
)


def hex_to_linear(h: str) -> tuple[float, float, float]:
    h = h.lstrip("#")
    vals = [int(h[i:i + 2], 16) / 255.0 for i in (0, 2, 4)]
    return tuple(v / 12.92 if v <= 0.04045 else ((v + 0.055) / 1.055) ** 2.4 for v in vals)


def mat_vec(m, v):
    return tuple(max(0.0, min(1.0, sum(m[r][c] * v[c] for c in range(3)))) for r in range(3))


def rgb_to_lab(rgb: tuple[float, float, float]) -> tuple[float, float, float]:
    r, g, b = rgb
    x = (0.4124564 * r + 0.3575761 * g + 0.1804375 * b) / 0.95047
    y = (0.2126729 * r + 0.7151522 * g + 0.0721750 * b) / 1.00000
    z = (0.0193339 * r + 0.1191920 * g + 0.9503041 * b) / 1.08883

    def f(t):
        return t ** (1.0 / 3.0) if t > 0.008856 else 7.787 * t + 16.0 / 116.0

    fx, fy, fz = f(x), f(y), f(z)
    return (116.0 * fy - 16.0, 500.0 * (fx - fy), 200.0 * (fy - fz))


def delta_e(a, b) -> float:
    return math.sqrt(sum((x - y) ** 2 for x, y in zip(a, b)))


def main() -> None:
    threshold = 12.0
    min_seen = 1e9
    issues = []
    for sim_name, mat in (("normal", None), ("deutan", DEUTAN), ("protan", PROTAN)):
        for k1, k2 in MEETING_PAIRS:
            c1 = hex_to_linear(fs.PALETTE_TOKENS[k1])
            c2 = hex_to_linear(fs.PALETTE_TOKENS[k2])
            if mat is not None:
                c1 = mat_vec(mat, c1)
                c2 = mat_vec(mat, c2)
            de = delta_e(rgb_to_lab(c1), rgb_to_lab(c2))
            min_seen = min(min_seen, de)
            if de < threshold:
                issues.append(f"{sim_name} {k1}-{k2}: deltaE={de:.2f} < {threshold}")
    if issues:
        for item in issues:
            print("COLORCHECK FAIL:", item)
        sys.exit(1)
    print(f"COLORCHECK_OK min_deltaE={min_seen:.2f} >= {threshold:.1f}")


if __name__ == "__main__":
    main()
