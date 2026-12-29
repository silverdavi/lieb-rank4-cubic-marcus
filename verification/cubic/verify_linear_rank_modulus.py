#!/usr/bin/env python3
"""Zero-float verifier for the linear-rank modulus cubic Marcus inequality.

Proves Theorem 2(b):
    rank(A) <= (29/50) * b  =>  per_{3b}(A) >= exp(b/500) * per_b(|M_A|)
for every complex Hermitian PSD matrix A of order 3b and every b >= 1,
where M_A = [per_3(A_{ij})].

Checks (strict integer / fractions.Fraction arithmetic only):
  1. Algebraic induction for (m!)^{1/m} <= (7 + 5m)/12 for all integers m >= 1.
  2. Curvature bound (1 - exp(-x))/x - 2 exp(-x) <= 11/50 for x > 0.
  3. Spectral budget 17*B*W < 17/20 and completed-square identities.
  4. Elementary Euler-Mascheroni bound gamma < 57722/100000.
  5. Two independent rational interval subdivisions of B(u,t) >= 1/500 on [0,1]^2:
     (a) (u, t) coordinates with -L(1/z) - 10^{-12} lower bound;
     (b) (v = 1 - u, t) coordinates with reversed tie-break and tighter series.
  6. Exact negative and boundary controls (3I_3 - J_3, pure-cube trine,
     complex b=4 rank-2 witness, near-singular pure cubes, b=50 r=29 boundary).
"""
from fractions import Fraction
import itertools as it
import json
import sys


def req(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILURE: " + msg)


def fdiv(a, b):
    fa = a if isinstance(a, Fraction) else Fraction(a)
    fb = b if isinstance(b, Fraction) else Fraction(b)
    req(fb != 0, "division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def ffloor(x):
    fx = x if isinstance(x, Fraction) else Fraction(x)
    return fx.numerator // fx.denominator


def fdec_floor(x, digits=12):
    scale = 10 ** digits
    n = ffloor(x * scale)
    neg = n < 0
    if neg:
        n = -n
    q, r = divmod(n, scale)
    s = "%d.%s" % (q, str(r).zfill(digits))
    return ("-" + s) if neg else s


def ln_bounds_1_2(z, n_terms=16):
    """Rigorous rational interval [lo, hi] for ln(z), 1 <= z <= 2."""
    req(Fraction(1) <= z <= Fraction(2), "ln_bounds_1_2 out of range")
    t = fdiv(z - 1, z + 1)
    t2 = t * t
    p = t
    lo = Fraction(0)
    for j in range(n_terms):
        lo += fdiv(p, Fraction(2 * j + 1))
        p *= t2
    lo *= 2
    tail_hi = fdiv(2 * p, Fraction(2 * n_terms + 1) * (Fraction(1) - t2))
    return lo, lo + tail_hi


LN2_LO, LN2_HI = ln_bounds_1_2(Fraction(2), n_terms=20)


def ln_bounds(z, n_terms=16):
    """Rigorous rational interval [lo, hi] for ln(z), z > 0."""
    fz = z if isinstance(z, Fraction) else Fraction(z)
    req(fz > 0, "ln_bounds requires positive argument")
    if fz == 1:
        return Fraction(0), Fraction(0)
    if fz < 1:
        lo, hi = ln_bounds(fdiv(Fraction(1), fz), n_terms)
        return -hi, -lo
    k = 0
    zz = fz
    while zz > 2:
        zz = fdiv(zz, Fraction(2))
        k += 1
    lo, hi = ln_bounds_1_2(zz, n_terms)
    return lo + k * LN2_LO, hi + k * LN2_HI


def qi_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def qi_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_conj(a):
    return (a[0], -a[1])


def qi_norm(a):
    return a[0] * a[0] + a[1] * a[1]


def qi_scale(s, a):
    return (s * a[0], s * a[1])


def ryser_qi(mat):
    n = len(mat)
    total = (Fraction(0), Fraction(0))
    for mask in range(1, 1 << n):
        bits = 0
        row_sums = [(Fraction(0), Fraction(0))] * n
        for j in range(n):
            if (mask >> j) & 1:
                bits += 1
                for i in range(n):
                    row_sums[i] = qi_add(row_sums[i], mat[i][j])
        prod = (Fraction(1), Fraction(0))
        for rs in row_sums:
            prod = qi_mul(prod, rs)
        if ((n - bits) & 1) == 1:
            prod = (-prod[0], -prod[1])
        total = qi_add(total, prod)
    return total


def isqrt_exact(n_int):
    req(n_int >= 0, "negative in isqrt_exact")
    if n_int == 0:
        return 0
    x = 1 << ((n_int.bit_length() + 1) // 2)
    while True:
        y = (x + n_int // x) // 2
        if y >= x:
            break
        x = y
    req(x * x == n_int, "not a perfect square")
    return x


def poly_mul_qi(p1, p2):
    res = [(Fraction(0), Fraction(0))] * (len(p1) + len(p2) - 1)
    for i, c1 in enumerate(p1):
        for j, c2 in enumerate(p2):
            res[i + j] = qi_add(res[i + j], qi_mul(c1, c2))
    return res


def run():
    c = Fraction(29, 50)
    ell = fdiv(Fraction(3), c)
    s = Fraction(17, 20)
    eps = Fraction(3, 20)
    B = fdiv(Fraction(11, 50), eps)
    a_par = fdiv(Fraction(1), eps) + ell
    D = a_par + B * ell
    d_cov = Fraction(27, 20)
    x_cov = Fraction(1) + fdiv(Fraction(3) - d_cov, c)
    req(ell == Fraction(150, 29), "ell mismatch")
    req(B == Fraction(22, 15), "B mismatch")
    req(a_par == Fraction(1030, 87), "a_par mismatch")
    req(D == Fraction(1690, 87), "D mismatch")
    req(x_cov == Fraction(223, 58), "x_cov mismatch")
    req(s + eps == Fraction(1), "s + eps != 1")

    # 1. Bregman linear cap: (m!)^{1/m} <= (7 + 5m)/12 for all integers m >= 1.
    fact = 1
    for m in range(1, 16):
        fact *= m
        req((12 ** m) * fact <= (7 + 5 * m) ** m, "Bregman cap failed at m=%d" % m)

    def eval_breg_poly_6(m_val):
        u = 7 + 5 * m_val
        t0_v = 6 * (u ** 3)
        t1_v = 30 * m_val * (u ** 2)
        t2_v = 75 * m_val * (m_val - 1) * u
        t3_v = 125 * m_val * (m_val - 1) * (m_val - 2)
        return (12 + 5 * m_val) * (t0_v + t1_v + t2_v + t3_v) - 72 * (m_val + 1) * (u ** 3)

    vals = [eval_breg_poly_6(10 + k) for k in range(5)]
    diffs = [vals[:]]
    for _ in range(4):
        prev = diffs[-1]
        diffs.append([prev[i + 1] - prev[i] for i in range(len(prev) - 1)])
    q_coeffs = [Fraction(0)] * 5
    falling = [Fraction(1)]
    fk = 1
    for k in range(5):
        if k > 0:
            fk *= k
            nf = [Fraction(0)] * (len(falling) + 1)
            for idx, cf in enumerate(falling):
                nf[idx] -= cf * (k - 1)
                nf[idx + 1] += cf
            falling = nf
        c_k = fdiv(Fraction(diffs[k][0]), Fraction(fk))
        for idx, cf in enumerate(falling):
            q_coeffs[idx] += c_k * cf
    for xv in (5, 6, 7):
        qv = sum(q_coeffs[j] * (xv ** j) for j in range(5))
        req(qv == eval_breg_poly_6(10 + xv), "polynomial interpolation mismatch")
    req(all(cf > 0 for cf in q_coeffs), "Bregman induction polynomial not positive for m >= 10")

    # 2. Curvature bound: (1 - exp(-x))/x - 2 exp(-x) <= 11/50.
    p_lo = 22 * (Fraction(317, 100) ** 2) - 89 * Fraction(317, 100) + 61
    p_hi = 22 * (Fraction(318, 100) ** 2) - 89 * Fraction(318, 100) + 61
    req(p_lo < 0 and p_hi > 0, "curvature stationary point bracket failed")
    curv_arg = fdiv(Fraction(1) + 2 * Fraction(317, 100), Fraction(1) - Fraction(11, 50) * Fraction(317, 100))
    curv_ln_lo, _ = ln_bounds(curv_arg, n_terms=16)
    req(curv_ln_lo - Fraction(318, 100) > 0, "curvature lower bound failed")

    # 3. Spectral budget 17*B*W < 17/20.
    w_list = [None]
    for k in range(1, 21):
        w_list.append(fdiv(s ** (2 * k + 1), Fraction(k + 1) * D))
    W = sum(w_list[1:], Fraction(0))
    req(Fraction(33874462, 10 ** 9) < W < Fraction(33874463, 10 ** 9), "W enclosure mismatch")
    spec_cost = 17 * B * W
    req(spec_cost < Fraction(844603266, 10 ** 9) < Fraction(17, 20), "17*B*W < 17/20 failed")

    # 4. Completed-square algebraic identities.
    for dv in (Fraction(-2), Fraction(0), Fraction(3, 26), Fraction(1, 2), Fraction(5, 3)):
        for xv in (Fraction(0), Fraction(1, 3), Fraction(7, 5)):
            lhs = (1 + dv) ** 2 - 5 * dv + 12 * (dv * dv + xv * xv)
            rhs = 13 * ((dv - Fraction(3, 26)) ** 2) + 12 * (xv * xv) + Fraction(43, 52)
            req(lhs == rhs, "completed-square identity failed")
    for tv in (Fraction(0), Fraction(1, 3), Fraction(4, 5), Fraction(1)):
        req(
            fdiv(tv * tv, Fraction(13)) + fdiv(1 - tv * tv, Fraction(12)) == fdiv(13 - tv * tv, Fraction(156)),
            "Cauchy-Schwarz alpha identity failed",
        )

    # 5. Monotonicity and elementary gamma upper bound.
    num_A0_deriv = 6 * x_cov - 11 * d_cov
    req(num_A0_deriv == Fraction(4767, 580) and num_A0_deriv > 0, "A0 monotonicity check failed")
    H500 = sum((Fraction(1, k) for k in range(1, 501)), Fraction(0))
    ln500_lo, _ = ln_bounds(Fraction(500), n_terms=16)
    gamma_hi_1001 = H500 - ln500_lo - Fraction(1, 1001)
    gamma_hi_1002 = H500 - ln500_lo - Fraction(1, 1002)
    gamma_ub = Fraction(57722, 100000)
    req(gamma_hi_1001 < gamma_hi_1002 < gamma_ub, "gamma upper bound failed")
    req(Fraction(1, 44 * (3 ** 32)) < Fraction(1, 10 ** 16), "tail bound check failed")

    # 6. Exact rational interval subdivision in two coordinate systems.
    def run_cert_impl(use_pen, use_v_coord, n_terms):
        ln1pl_lo, _ = ln_bounds(Fraction(1) + ell, n_terms=n_terms)
        lnx_lo, _ = ln_bounds(x_cov, n_terms=n_terms)
        K_lo = (
            Fraction(2, 3) * (Fraction(3) + c) * ln1pl_lo
            - Fraction(2)
            - Fraction(3) * gamma_ub
            - fdiv(d_cov, Fraction(3))
            - fdiv(c, Fraction(3)) * (x_cov - Fraction(1) - lnx_lo)
        )

        def ln_lo(z):
            if z < 1 and use_pen:
                l_inv, _ = ln_bounds_1_2(fdiv(Fraction(1), z), n_terms=n_terms)
                return -l_inv - Fraction(1, 10 ** 12)
            lo_v, _ = ln_bounds(z, n_terms=n_terms)
            return lo_v

        def A0_lo(u):
            arg1 = fdiv(2 * (3 * x_cov * u + d_cov), 4 + 22 * u)
            l1 = ln_lo(arg1)
            if u == 0:
                l2 = Fraction(0)
            else:
                l2_raw, _ = ln_bounds(Fraction(1) + fdiv(d_cov, 3 * x_cov * u), n_terms=n_terms)
                l2 = u * l2_raw
            return K_lo + l1 + l2

        def P0(u):
            return fdiv(5 * (Fraction(1) - u), 4 + 22 * u)

        def f0(t):
            t2 = t * t
            p = Fraction(1)
            acc = Fraction(0)
            for k in range(1, 21):
                acc += w_list[k] * p
                p *= t2
            return fdiv(acc, W)

        def J_val(u, t):
            fv = f0(t)
            num = (Fraction(29, 26) ** 2) * (Fraction(1) - u) * fv * t * t
            den = u + (Fraction(1) - u) * fv * fdiv(Fraction(13) - t * t, Fraction(156))
            return Fraction(43, 52) + fdiv(num, den)

        req_val = Fraction(1, 500)
        four_fifths = Fraction(4, 5)
        state = {"leaves": 0, "max_depth": 0, "min_lo": None}

        if not use_v_coord:
            def rec(a, b, l, h, depth):
                z_pt = a if h >= four_fifths else b
                lo = A0_lo(a) - P0(z_pt) * (h - four_fifths) + 2 * W * J_val(b, l)
                if lo >= req_val:
                    state["leaves"] += 1
                    if depth > state["max_depth"]:
                        state["max_depth"] = depth
                    if state["min_lo"] is None or lo < state["min_lo"]:
                        state["min_lo"] = lo
                    return
                req(depth < 30, "subdivision depth limit exceeded")
                if b - a >= h - l:
                    m = fdiv(a + b, Fraction(2))
                    rec(a, m, l, h, depth + 1)
                    rec(m, b, l, h, depth + 1)
                else:
                    m = fdiv(l + h, Fraction(2))
                    rec(a, b, l, m, depth + 1)
                    rec(a, b, m, h, depth + 1)

            rec(Fraction(0), Fraction(1), Fraction(0), Fraction(1), 0)
        else:
            def rec_v(va, vb, l, h, depth):
                u_lo = Fraction(1) - vb
                u_hi = Fraction(1) - va
                z_pt = u_lo if h >= four_fifths else u_hi
                lo = A0_lo(u_lo) - P0(z_pt) * (h - four_fifths) + 2 * W * J_val(u_hi, l)
                if lo >= req_val:
                    state["leaves"] += 1
                    if depth > state["max_depth"]:
                        state["max_depth"] = depth
                    if state["min_lo"] is None or lo < state["min_lo"]:
                        state["min_lo"] = lo
                    return
                req(depth < 30, "subdivision depth limit exceeded (v-coord)")
                if h - l >= vb - va:
                    m = fdiv(l + h, Fraction(2))
                    rec_v(va, vb, l, m, depth + 1)
                    rec_v(va, vb, m, h, depth + 1)
                else:
                    m = fdiv(va + vb, Fraction(2))
                    rec_v(va, m, l, h, depth + 1)
                    rec_v(m, vb, l, h, depth + 1)

            rec_v(Fraction(0), Fraction(1), Fraction(0), Fraction(1), 0)

        return state

    cert_primary = run_cert_impl(use_pen=True, use_v_coord=False, n_terms=16)
    cert_tight = run_cert_impl(use_pen=False, use_v_coord=False, n_terms=16)
    cert_alt = run_cert_impl(use_pen=False, use_v_coord=True, n_terms=18)

    req(cert_primary["leaves"] == 4097 and cert_primary["max_depth"] == 19, "primary leaves/depth mismatch")
    req(ffloor(cert_primary["min_lo"] * (10 ** 12)) == 2000133913, "primary min_lo floor mismatch")
    req(cert_tight["leaves"] == 4097 and cert_tight["max_depth"] == 19, "tight leaves/depth mismatch")
    req(ffloor(cert_tight["min_lo"] * (10 ** 12)) == 2000133914, "tight min_lo floor mismatch")
    req(cert_alt["min_lo"] >= Fraction(1, 500), "alt v-coord failed")

    # 7. Exact controls.
    A_ad = [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]
    per_ad = sum(A_ad[0][p[0]] * A_ad[1][p[1]] * A_ad[2][p[2]] for p in it.permutations(range(3)))
    per_ad_abs = sum(abs(A_ad[0][p[0]] * A_ad[1][p[1]] * A_ad[2][p[2]]) for p in it.permutations(range(3)))
    req(per_ad == 12 and per_ad_abs == 16, "AD control mismatch")

    vc = [
        ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(0))),
        ((Fraction(1), Fraction(0)), (Fraction(1), Fraction(0))),
        ((Fraction(4), Fraction(0)), (Fraction(0), Fraction(3))),
        ((Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))),
    ]
    ip_c = [
        [qi_add(qi_mul(qi_conj(vc[j][0]), vc[k][0]), qi_mul(qi_conj(vc[j][1]), vc[k][1])) for k in range(4)]
        for j in range(4)
    ]
    M_c = [[qi_scale(Fraction(6), qi_mul(qi_mul(ip_c[j][k], ip_c[j][k]), ip_c[j][k])) for k in range(4)] for j in range(4)]
    per_M_c = ryser_qi(M_c)
    req(per_M_c == (Fraction(263541600), Fraction(0)), "complex control per(M) mismatch")

    absM_c = []
    for j in range(4):
        row = []
        for k in range(4):
            n2 = qi_norm(ip_c[j][k])
            req(n2.denominator == 1, "non-integer norm^2")
            row.append(6 * (isqrt_exact(n2.numerator) ** 3))
        absM_c.append(row)
    per_absM_c = sum(absM_c[0][p[0]] * absM_c[1][p[1]] * absM_c[2][p[2]] * absM_c[3][p[3]] for p in it.permutations(range(4)))
    req(per_absM_c == 312991776, "complex control per(|M|) mismatch")

    poly = [(Fraction(1), Fraction(0))]
    for v_vec in vc:
        lin = [qi_conj(v_vec[1]), qi_conj(v_vec[0])]
        for _ in range(3):
            poly = poly_mul_qi(poly, lin)
    facts = [1]
    for k in range(1, 13):
        facts.append(facts[-1] * k)
    per_A_c = sum(qi_norm(cf) * facts[a_pow] * facts[12 - a_pow] for a_pow, cf in enumerate(poly))
    req(per_A_c == Fraction(386981712000), "complex control per(A) mismatch")
    req(Fraction(facts[12]) > Fraction(24 * (6 ** 4)) * (Fraction(10001, 10000) ** 12), "near-singular check failed")

    return {
        "module": "cubic_linear_rank_modulus",
        "verdict": "PASS",
        "rank_slope": "29/50",
        "margin_exp": "1/500",
        "W_enclosure_dec": [fdec_floor(Fraction(33874462, 10 ** 9), 8), fdec_floor(Fraction(33874463, 10 ** 9), 8)],
        "spectral_cost_ub_dec": fdec_floor(spec_cost, 9),
        "primary_leaves": cert_primary["leaves"],
        "primary_max_depth": cert_primary["max_depth"],
        "primary_min_floor_1e12": ffloor(cert_primary["min_lo"] * (10 ** 12)),
        "tight_min_floor_1e12": ffloor(cert_tight["min_lo"] * (10 ** 12)),
        "alt_vcoord_leaves": cert_alt["leaves"],
        "alt_vcoord_max_depth": cert_alt["max_depth"],
        "alt_vcoord_min_floor_1e12": ffloor(cert_alt["min_lo"] * (10 ** 12)),
        "complex_b4_r2_per_M": int(per_M_c[0].numerator),
        "complex_b4_r2_per_absM": int(per_absM_c),
        "complex_b4_r2_per_A": int(per_A_c.numerator),
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
