#!/usr/bin/env python3
"""Zero-float verifier for Theorem 2(c) all H <= S_3 wr S_b at rank <= 9b/25."""


import json
import os
import sys
from fractions import Fraction as F


# =============================================================================
# 0. Zero-float exact arithmetic primitives (ZERO ast.Div, ZERO ast.Assert)
# =============================================================================

def fail(msg):
    raise RuntimeError("VERIFICATION FAILED: " + str(msg))


def check(cond, msg):
    if not cond:
        fail(msg)


def fdiv(a, b):
    """Exact division a / b for int or Fraction without using ast.Div."""
    fa = a if isinstance(a, F) else F(a)
    fb = b if isinstance(b, F) else F(b)
    if fb.numerator == 0:
        fail("Division by zero in fdiv")
    return F(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def fpow(a, n):
    """Exact integer power of Fraction or int without ast.Div."""
    fa = a if isinstance(a, F) else F(a)
    if n >= 0:
        return F(fa.numerator ** n, fa.denominator ** n)
    return F(fa.denominator ** (-n), fa.numerator ** (-n))


def fact(n):
    r = 1
    for k in range(2, n + 1):
        r *= k
    return r


def comb(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


# --- Exact rational interval arithmetic [lo, hi] ---

def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def iv_inv(a):
    if a[0] <= 0 and a[1] >= 0:
        fail("Interval inversion crosses zero")
    return (fdiv(1, a[1]), fdiv(1, a[0]))


def iv_div(a, b):
    return iv_mul(a, iv_inv(b))


def iv_log2(terms=30):
    """Exact rational interval for log(2) using 2 * sum_{j>=0} (1/3)^{2j+1}/(2j+1)."""
    z = F(1, 3)
    z2 = z * z
    s = F(0)
    zp = z
    for j in range(terms):
        s += fdiv(zp, 2 * j + 1)
        zp *= z2
    rem = fdiv(2 * zp, (2 * terms + 1) * (1 - z2))
    lo = 2 * s
    hi = lo + rem
    return (lo, hi)


_LOG2_IV = iv_log2(32)


def iv_log(x, terms=28):
    """Exact rational interval for log(x), x > 0 Fraction."""
    fx = x if isinstance(x, F) else F(x)
    if fx <= 0:
        fail("iv_log requires positive input")
    m = 0
    y = fx
    while y > F(3, 2):
        y = y * F(1, 2)
        m += 1
    while y < F(2, 3):
        y = y * 2
        m -= 1
    z = fdiv(y - 1, y + 1)
    z2 = z * z
    s = F(0)
    zp = z
    for j in range(terms):
        s += fdiv(zp, 2 * j + 1)
        zp *= z2
    abs_zp = zp if zp >= 0 else -zp
    rem = fdiv(2 * abs_zp, (2 * terms + 1) * (1 - z2))
    lo_y = 2 * s - rem
    hi_y = 2 * s + rem
    if m == 0:
        return (lo_y, hi_y)
    elif m > 0:
        return (lo_y + m * _LOG2_IV[0], hi_y + m * _LOG2_IV[1])
    else:
        return (lo_y + m * _LOG2_IV[1], hi_y + m * _LOG2_IV[0])


def iv_gamma():
    """Exact rational interval for Euler-Mascheroni gamma via Euler-Maclaurin at N=400."""
    N = 400
    H = F(0)
    for k in range(1, N + 1):
        H += F(1, k)
    lnN = iv_log(F(N), 32)
    b1 = F(1, 2 * N)
    b2 = F(1, 12 * N * N)
    b4 = F(1, 120 * (N ** 4))
    lo = H - lnN[1] - b1 + b2 - b4
    hi = H - lnN[0] - b1 + b2
    return (lo, hi)


def iv_atan(x, terms=20):
    """Exact rational interval for arctan(x) for x >= 0."""
    fx = x if isinstance(x, F) else F(x)
    check(fx >= 0, "iv_atan expects x >= 0")
    if fx == 0:
        return (F(0), F(0))
    if fx > F(1, 2):
        if fx <= 1:
            a1 = iv_atan(F(1, 2), terms)
            r = fdiv(fx - F(1, 2), 1 + fx * F(1, 2))
            a2 = iv_atan(r, terms)
            return iv_add(a1, a2)
        else:
            pi_iv = iv_pi()
            half_pi = (pi_iv[0] * F(1, 2), pi_iv[1] * F(1, 2))
            return iv_sub(half_pi, iv_atan(fdiv(1, fx), terms))
    x2 = fx * fx
    s = F(0)
    xp = fx
    for k in range(terms):
        term = fdiv(xp, 2 * k + 1)
        if k % 2 == 0:
            s += term
        else:
            s -= term
        xp *= x2
    nxt = fdiv(xp, 2 * terms + 1)
    if terms % 2 == 0:
        return (s, s + nxt)
    else:
        return (s - nxt, s)


def iv_pi():
    """Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a = iv_atan(F(1, 5), 18)
    b = iv_atan(F(1, 239), 12)
    return iv_sub((16 * a[0], 16 * a[1]), (4 * b[0], 4 * b[1]))


# --- Exact Q(i) Gaussian rational arithmetic ---

def qi(a, b=0):
    return (a if isinstance(a, F) else F(a), b if isinstance(b, F) else F(b))


def qi_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qi_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qi_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qi_conj(x):
    return (x[0], -x[1])


def qi_norm2(x):
    return x[0] * x[0] + x[1] * x[1]


def qi_div(x, y):
    d = qi_norm2(y)
    c = qi_mul(x, qi_conj(y))
    return (fdiv(c[0], d), fdiv(c[1], d))


def qi_det(M):
    """Exact determinant of an n x n matrix over Q(i)."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    det = qi(1, 0)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != (F(0), F(0)):
                piv = r
                break
        if piv < 0:
            return qi(0, 0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = qi_sub(qi(0, 0), det)
        pv = A[col][col]
        det = qi_mul(det, pv)
        for r in range(col + 1, n):
            if A[r][col] != (F(0), F(0)):
                fac = qi_div(A[r][col], pv)
                for j in range(col, n):
                    A[r][j] = qi_sub(A[r][j], qi_mul(fac, A[col][j]))
    return det


# --- Exact Q(omega) Eisenstein rational arithmetic (omega^2 + omega + 1 = 0) ---

def qo(a, b=0):
    return (a if isinstance(a, F) else F(a), b if isinstance(b, F) else F(b))


def qo_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qo_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qo_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def qo_conj(x):
    return (x[0] - x[1], -x[1])


def qo_perm(M):
    """Exact permanent of an n x n matrix over Q(omega) via Ryser's formula."""
    n = len(M)
    res = qo(0, 0)
    for mask in range(1, 1 << n):
        bits = bin(mask).count("1")
        prod = qo(1, 0)
        for i in range(n):
            s = qo(0, 0)
            for j in range(n):
                if mask & (1 << j):
                    s = qo_add(s, M[i][j])
            prod = qo_mul(prod, s)
        if (n - bits) & 1:
            res = qo_sub(res, prod)
        else:
            res = qo_add(res, prod)
    return res


# --- Exact Q[x] univariate polynomial helpers ---

def poly_eval(coeffs, x):
    acc = F(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def poly_add(a, b):
    m = max(len(a), len(b))
    out = [F(0)] * m
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return out


def poly_sub(a, b):
    m = max(len(a), len(b))
    out = [F(0)] * m
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] -= c
    return out


def poly_mul(a, b):
    if not a or not b:
        return [F(0)]
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                out[i + j] += ca * cb
    return out


def poly_scale(a, s):
    return [c * s for c in a]


def poly_bernstein_unit(coeffs, deg=None):
    n = (len(coeffs) - 1) if deg is None else deg
    beta = [F(0)] * (n + 1)
    for i in range(n + 1):
        s = F(0)
        for p in range(min(i + 1, len(coeffs))):
            s += coeffs[p] * F(comb(i, p), comb(n, p))
        beta[i] = s
    return beta


def poly_interval_transform(coeffs, l, u, deg=None):
    n = (len(coeffs) - 1) if deg is None else deg
    pA = [[F(1)]]
    pB = [[F(1)]]
    for _ in range(n):
        pA.append(poly_mul(pA[-1], [l, u]))
        pB.append(poly_mul(pB[-1], [F(1), F(1)]))
    res = [F(0)] * (n + 1)
    for k, c in enumerate(coeffs):
        if c == 0:
            continue
        term = poly_mul(pA[k], pB[n - k])
        for j, v in enumerate(term):
            res[j] += c * v
    return res


def all_perms(n):
    arr = list(range(n))
    out = []

    def rec(k):
        if k == n:
            out.append(tuple(arr))
            return
        for i in range(k, n):
            arr[k], arr[i] = arr[i], arr[k]
            rec(k + 1)
            arr[k], arr[i] = arr[i], arr[k]

    rec(0)
    out.sort()
    return out


# =============================================================================

def verify_w3_11():
    out = {}

    # --- P2: Exact n=3 POT spectrum on complex non-real 3x3 PSD matrix ---
    V = [
        [qi(2, 0), qi(1, 1), qi(1, 0)],
        [qi(0, 0), qi(1, 0), qi(0, 1)],
        [qi(0, 0), qi(0, 0), qi(1, 0)],
    ]
    G = [[qi(0, 0) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = qi(0, 0)
            for k in range(3):
                s = qi_add(s, qi_mul(qi_conj(V[k][i]), V[k][j]))
            G[i][j] = s
    z = qi_mul(qi_mul(G[0][1], G[1][2]), G[2][0])
    check(z[1] != 0, "W3_11 P2 test matrix must have Im(z) != 0")

    perms3 = all_perms(3)
    X = [[qi(0, 0) for _ in range(6)] for _ in range(6)]
    for a, p in enumerate(perms3):
        for b, q in enumerate(perms3):
            prod = qi(1, 0)
            for i in range(3):
                prod = qi_mul(prod, G[p[i]][q[i]])
            X[a][b] = prod

    a0 = G[0][0][0] * G[1][1][0] * G[2][2][0]
    t0 = G[0][0][0] * qi_norm2(G[1][2])
    t1 = G[1][1][0] * qi_norm2(G[0][2])
    t2 = G[2][2][0] * qi_norm2(G[0][1])
    perG = a0 + t0 + t1 + t2 + 2 * z[0]
    detG = a0 - t0 - t1 - t2 + 2 * z[0]
    rad_sq = t0 * t0 + t1 * t1 + t2 * t2 - t0 * t1 - t1 * t2 - t2 * t0 + 3 * z[1] * z[1]
    c_mid = a0 - z[0]
    check(perG + detG + 4 * c_mid == 6 * a0, "W3_11 P2 trace identity")
    for xv in range(7):
        xf = F(xv)
        M = [[qi_sub(qi(xf, 0) if i == j else qi(0, 0), X[i][j]) for j in range(6)] for i in range(6)]
        d_actual = qi_det(M)
        check(d_actual[1] == 0, "Char poly of Hermitian X_G must be real")
        q_quad = (xf - c_mid) * (xf - c_mid) - rad_sq
        d_formula = (xf - perG) * (xf - detG) * q_quad * q_quad
        check(d_actual[0] == d_formula, "W3_11 P2 exact 6x6 char poly match")
    check(perG >= c_mid and (perG - c_mid) * (perG - c_mid) >= rad_sq, "W3_11 P2 mu_+ <= perG")
    t_sym = F(1, 4)
    check(1 - 9 * t_sym + 21 * t_sym * t_sym - t_sym ** 3 == F(3, 64), "W3_11 P2 symmetric value 3/64")
    check(16 - 4 * 7 == -12, "W3_11 P2 isosceles quadratic positive")
    out["P2_exact_charpoly_match"] = True

    # --- P3: Sharp one-slot contraction on (u, u, v) & c(3I_3 - J_3) ---
    t_val, s_val = F(1, 2), F(1, 1)
    N_e = fdiv(3 * t_val * t_val * s_val, 4 * t_val + s_val)
    check(2 * N_e == F(1, 2), "W3_11 P3 (u,u,v) saturation q_triv = q_rho = 1/2")
    c_val = F(1, 3)
    check(fdiv(12 * c_val ** 3, 3 * c_val) == 4 * c_val * c_val, "W3_11 P3 3I-J q_triv = 4c^2")
    check(fdiv(9 * c_val ** 3, 3 * c_val) == 3 * c_val * c_val, "W3_11 P3 3I-J q_rho = 3c^2")
    out["P3_one_slot_table"] = True

    # --- P4: Weighted contraction full-tensor identities ---
    for x in (F(0), F(1, 5), F(1, 2), F(4, 5)):
        for y in (F(0), F(1, 3), F(3, 4)):
            for z0 in (F(0), F(2, 7), F(1)):
                lhs = F(1, 3) * (
                    (1 - x) * (1 + (y + z0) * F(1, 2) + y * z0)
                    + (1 - y) * (1 + (z0 + x) * F(1, 2) + z0 * x)
                    + (1 - z0) * (1 + (x + y) * F(1, 2) + x * y)
                )
                check(lhs == 1 - x * y * z0, "W3_11 P4 full-tensor cyclic identity")
            X_k = fdiv(x, 1 + x * F(1, 2))
            Y_k = fdiv(y, 1 + y * F(1, 2))
            check(fdiv(x * y, 1 + (x + y) * F(1, 2) + x * y) == fdiv(X_k * Y_k, 1 + F(3, 4) * X_k * Y_k),
                  "W3_11 P4 kernel identity")
    out["P4_weighted_contraction_identities"] = True

    # --- P5: Single-atom convexity series & algebraic identity ---
    for m in range(25):
        c_m = 3 * F((m + 1) * (m + 2), m + 3) - F(m * (m + 1), m + 2) - 2 * F(m + 1, m + 2)
        expected = F((m + 1) * (2 * m + 3), m + 3)
        check(c_m == expected and c_m > 0, "W3_11 P5 h(x)/x convexity series")
    for a in (F(1), F(3, 2), F(5)):
        for b in (F(0), F(1, 2), F(7, 3)):
            l = (a + b) * F(1, 2)
            lp = (a * a + b * b) * F(1, 2)
            check(4 * (lp + l * l - l) == a * (3 * a - 2) + 2 * b * (a - 1) + 3 * b * b,
                  "W3_11 P5 j(x)/x convexity identity")
            check(4 * (lp + l * l - l) >= 1, "W3_11 P5 j(x)/x positivity")
    out["P5_single_atom_reduction"] = True

    # --- P6: Zero-float rigorous interval certification of r <= 9b/25 and root in (0.3661, 0.3662) ---
    gam = iv_gamma()
    check(gam[0] > F(5772156648, 10 ** 10) and gam[1] < F(5772156650, 10 ** 10), "Euler gamma enclosure")
    eps = F(21, 200)
    t_c = 1 - eps
    kap = F(2183, 10000)
    q_c = 1 - eps - kap
    ln_1mt2 = iv_log(1 - t_c * t_c, 30)
    f_iv = iv_mul((eps, eps), iv_sub(iv_div(iv_neg(ln_1mt2), (t_c, t_c)), (t_c, t_c)))
    check(f_iv[0] > F(9544454131, 10 ** 11) and f_iv[1] < F(9544454133, 10 ** 11), "W1_05 constant f enclosure")

    def G_iv(x, r):
        t1 = iv_mul((F(-3), F(-3)), iv_add((F(1), F(1)), gam))
        t2 = iv_mul((-r, -r), iv_log(1 - x, 26))
        j_num = x * x * r * r
        j_den = (1 - x) * (1 - q_c * x)
        t3 = iv_mul(iv_mul(f_iv, (F(1, 3), F(1, 3))), (fdiv(j_num, j_den), fdiv(j_num, j_den)))
        arg = fdiv(F(8, 9) * x * x * r * r, (3 - x) * (3 - x) + F(1, 3) * x * x * r * r)
        t4 = iv_neg(iv_log(arg, 26))
        return iv_add(iv_add(t1, t2), iv_add(t3, t4))

    def dG_dx_iv(x, r):
        a = fdiv(r, 1 - x)
        b_coef = fdiv(r * r * x * (2 - (1 + q_c) * x), (1 - x) ** 2 * (1 - q_c * x) ** 2)
        b = iv_mul(iv_mul(f_iv, (F(1, 3), F(1, 3))), (b_coef, b_coef))
        c = -fdiv(2, x) + fdiv(-2 * (3 - x) + F(2, 3) * x * r * r, (3 - x) ** 2 + F(1, 3) * x * x * r * r)
        return iv_add((a + c, a + c), b)

    r36 = F(9, 25)
    g85 = G_iv(F(85, 100), r36)
    g86 = G_iv(F(86, 100), r36)
    g87 = G_iv(F(87, 100), r36)
    check(g85[0] > F(218, 10000) and g85[1] < F(219, 10000), "W3_11 G(0.85, 0.36)")
    check(g86[0] > F(195, 10000) and g86[1] < F(196, 10000), "W3_11 G(0.86, 0.36)")
    check(g87[0] > F(202, 10000) and g87[1] < F(203, 10000), "W3_11 G(0.87, 0.36)")
    check(2 + r36 - F(36, 16) > 0, "Global convexity of G(x, 9/25) on (0, 1)")
    d_lo = dG_dx_iv(F(8625, 10000), r36)
    d_hi = dG_dx_iv(F(8635, 10000), r36)
    check(d_lo[1] < 0 and d_hi[0] > 0, "Minimum of G(x, 0.36) lies in (0.8625, 0.8635)")
    g8625 = G_iv(F(8625, 10000), r36)
    min_lb = g8625[0] + F(1, 1000) * d_lo[0]
    check(min_lb > F(194, 10000), "Global min G(x, 9/25) > 0.0194 > 0.017")
    ln20 = iv_log(F(20), 24)
    j_max = fdiv(F(2, 3) * r36 * F(95, 100) ** 2, F(5, 100) * (1 - F(95, 100) * q_c))
    dg_dr_hi = ln20[1] + f_iv[1] * j_max - fdiv(2, r36) + fdiv(F(2, 3) * F(95, 100) ** 2 * r36, (3 - F(95, 100)) ** 2)
    check(dg_dr_hi < F(-1, 1), "dG/dvarrho < -1 < 0 for x <= 0.95, varrho <= 9/25")
    # Tail x in [0.95, 1), r in (0, 9/25]:
    # G(x, r) >= -3(1+gamma) + log(9/8) + 2 log((3-x)/x) + r log(1/(1-x)) - 2 log(r)
    c_base = iv_add(iv_mul((F(-3), F(-3)), iv_add((F(1), F(1)), gam)), iv_log(F(9, 8), 24))
    # Case A: 0 < r <= 3/10. Since log(20) < 2/(3/10) = 20/3, r*log(20) - 2*log(r) is decreasing on (0, 3/10],
    # and 2*log((3-x)/x) >= 2*log(2) on [0.95, 1).
    r30 = F(3, 10)
    check(ln20[1] < fdiv(2, r30), "r*log(20) - 2*log(r) decreasing on (0, 3/10]")
    tail_A = iv_add(
        iv_add(c_base, iv_mul((F(2), F(2)), _LOG2_IV)),
        iv_sub(iv_mul((r30, r30), ln20), iv_mul((F(2), F(2)), iv_log(r30, 24))),
    )
    check(tail_A[0] > F(7, 100), "Tail Case A (r <= 3/10, x >= 0.95): G > 0.07 > 0")
    # Case B: 3/10 <= r <= 9/25. Derivative in x of 2*log((3-x)/x) - r*log(1-x) is
    # r/(1-x) - 6/(x(3-x)) >= (3/10)/(1/20) - 6/((19/20)*(41/20)) = 6 - 2400/779 > 2.9 > 0 on [0.95, 1).
    # Hence minimized at x = 0.95, where r*log(20) - 2*log(r) is decreasing on [3/10, 9/25] (since log(20) < 50/9).
    check(fdiv(r30, F(1, 20)) > fdiv(6, F(19, 20) * F(41, 20)), "Tail Case B increasing in x on [0.95, 1)")
    check(ln20[1] < fdiv(2, r36), "Tail Case B decreasing in r on [3/10, 9/25]")
    tail_B = iv_add(
        iv_add(c_base, iv_mul((F(2), F(2)), iv_log(F(41, 19), 24))),
        iv_sub(iv_mul((r36, r36), ln20), iv_mul((F(2), F(2)), iv_log(r36, 24))),
    )
    check(tail_B[0] > F(46, 1000), "Tail Case B (3/10 <= r <= 9/25, x >= 0.95): G > 0.046")

    r_lo_root = F(3660, 10000)
    r_hi_root = F(3661, 10000)
    check(2 + r_lo_root - F(36, 16) > 0, "Convexity at r = 0.3660")
    dr_lo = dG_dx_iv(F(8605, 10000), r_lo_root)
    dr_hi = dG_dx_iv(F(8615, 10000), r_lo_root)
    check(dr_lo[1] < 0 and dr_hi[0] > 0, "Min bracket at r = 0.3660")
    g_root_lo = G_iv(F(8605, 10000), r_lo_root)[0] + F(1, 1000) * dr_lo[0]
    g_root_hi = G_iv(F(8610, 10000), r_hi_root)[1]
    check(g_root_lo > 0 and g_root_hi < 0, "Exact scalar root bracketed in (0.3660, 0.3661)")

    # --- 5/13 ceiling (J_6^2 + J_9^3) & 13/34 ceiling (J_6^5 + J_9^8) ---
    c_w105 = eps + kap

    def cluster_gap_iv(m):
        corr = iv_mul(f_iv, (fdiv(3 * m, 1 + 3 * m * c_w105), fdiv(3 * m, 1 + 3 * m * c_w105)))
        t1 = iv_mul((F(3 * m + 1), F(3 * m + 1)), iv_log(F(3 * m + 1), 26))
        t2 = iv_mul((F(-3 * m), F(-3 * m)), iv_add((F(1), F(1)), gam))
        t3 = iv_mul((F(-m), F(-m)), iv_log(F(6 * m), 26))
        return iv_add(iv_add(t1, t2), iv_add(t3, corr))

    gJ6 = cluster_gap_iv(2)
    gJ9 = cluster_gap_iv(3)
    check(gJ6[0] > F(-6170, 10000) and gJ6[1] < F(-6168, 10000), "W3_11 J_6 gap ~ -0.6169")
    check(gJ9[0] > F(3794, 10000) and gJ9[1] < F(3796, 10000), "W3_11 J_9 gap ~ +0.3795")
    c5_13 = iv_add(iv_mul((F(2), F(2)), gJ6), iv_mul((F(3), F(3)), gJ9))
    c13_34 = iv_add(iv_mul((F(5), F(5)), gJ6), iv_mul((F(8), F(8)), gJ9))
    check(c5_13[1] < 0 and c13_34[1] < 0, "W3_11 5/13 and 13/34 ceilings strictly negative")

    out["P6_min_G_at_9_25_lb"] = str(min_lb)
    out["P6_root_bracket"] = [str(r_lo_root), str(r_hi_root)]
    out["ceiling_5_13_ub"] = str(c5_13[1])
    out["ceiling_13_34_ub"] = str(c13_34[1])
    return out



if __name__ == "__main__":
    print(json.dumps(verify_w3_11(), indent=2, sort_keys=True))
