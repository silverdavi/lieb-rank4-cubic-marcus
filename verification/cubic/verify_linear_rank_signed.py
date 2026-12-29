#!/usr/bin/env python3
"""Zero-float verifier for Theorem 2(a): signed cubic Marcus at rank <= 313b/500."""

import ast
import itertools
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction


def req(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def ast_self_audit(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    floats = 0
    complexes = 0
    divs = 0
    asserts = 0
    forbidden_imports = []
    forbidden_calls = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                floats += 1
            elif isinstance(node.value, complex):
                complexes += 1
        elif isinstance(node, ast.Div):
            divs += 1
        elif isinstance(node, ast.Assert):
            asserts += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("math", "cmath", "numpy", "scipy", "decimal"):
                    forbidden_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module in ("math", "cmath", "numpy", "scipy", "decimal"):
                forbidden_imports.append(node.module)
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
                forbidden_calls.append(node.func.id)
    req(
        floats == 0 and complexes == 0 and divs == 0 and asserts == 0
        and not forbidden_imports and not forbidden_calls,
        f"AST audit failed: floats={floats}, complexes={complexes}, divs={divs}, "
        f"asserts={asserts}, imports={forbidden_imports}, calls={forbidden_calls}",
    )
    return {
        "floats": floats,
        "complex_literals": complexes,
        "ast_Div": divs,
        "ast_Assert": asserts,
        "forbidden_imports": len(forbidden_imports),
        "forbidden_calls": len(forbidden_calls),
    }


# Exact rational arithmetic helpers (zero ast.Div!)
def qf(num, den=1):
    return Fraction(num, den)


def qdiv(a, b):
    fa = a if isinstance(a, Fraction) else Fraction(a)
    fb = b if isinstance(b, Fraction) else Fraction(b)
    req(fb.numerator != 0, "division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def qinv(a):
    fa = a if isinstance(a, Fraction) else Fraction(a)
    req(fa.numerator != 0, "zero inverse")
    return Fraction(fa.denominator, fa.numerator)


def int_isqrt(n):
    req(n >= 0, "negative isqrt")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def floor_int_scale(f, S):
    fa = f if isinstance(f, Fraction) else Fraction(f)
    return (fa.numerator * S) // fa.denominator


def ceil_int_scale(f, S):
    fa = f if isinstance(f, Fraction) else Fraction(f)
    return -((-fa.numerator * S) // fa.denominator)


def floor_p(f, p):
    S = 10 ** p
    return Fraction(floor_int_scale(f, S), S)


def ceil_p(f, p):
    S = 10 ** p
    return Fraction(ceil_int_scale(f, S), S)


def binom(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    m = k if k < n - k else n - k
    for i in range(m):
        r = (r * (n - i)) // (i + 1)
    return r



def verify_V02_W6_01():
    def J_atanh(z):
        z2 = z * z
        pw = z
        s = Fraction(0)
        for j in range(18):
            s += qdiv(pw, 2 * j + 1)
            pw *= z2
        return 2 * s

    J_1_3 = J_atanh(Fraction(1, 3))

    def log_lo(x):
        y = x if isinstance(x, Fraction) else Fraction(x)
        req(y > 0, "log_lo pos")
        n = 0
        while y >= 2:
            y = Fraction(y.numerator, y.denominator * 2)
            n += 1
        while y < 1:
            y = Fraction(y.numerator * 2, y.denominator)
            n -= 1
        z = qdiv(y - 1, y + 1)
        val = n * J_1_3 + J_atanh(z) - Fraction(1, 10 ** 16)
        return floor_p(val, 12)

    def log_hi(x):
        return log_lo(x) + Fraction(2, 10 ** 12)

    def sqrt_up(x):
        fa = x if isinstance(x, Fraction) else Fraction(x)
        req(fa >= 0, "sqrt_up nonneg")
        if fa == 0:
            return Fraction(0)
        S = 10 ** 12
        num = (fa.numerator * (S * S)) // fa.denominator
        k = int_isqrt(num)
        if k * k * fa.denominator < fa.numerator * (S * S):
            k += 1
        return Fraction(k, S)

    def sqrt_dn(x):
        fa = x if isinstance(x, Fraction) else Fraction(x)
        req(fa >= 0, "sqrt_dn nonneg")
        if fa == 0:
            return Fraction(0)
        S = 10 ** 12
        num = (fa.numerator * (S * S)) // fa.denominator
        return Fraction(int_isqrt(num), S)

    # --- 1. Curvature kappa = 0.2184 ---
    kappa = Fraction(2184, 10000)
    def q_curv(x): return 2 * kappa * x * x - (2 - kappa) * x + 1 + kappa
    r_lo = Fraction(32097, 10000)
    r_hi = Fraction(32098, 10000)
    req(q_curv(r_lo) < 0 and q_curv(r_hi) > 0, "curv root")
    curv_margin = log_lo(qdiv(1 + 2 * r_lo, 1 - kappa * r_lo)) - r_hi
    req(curv_margin > Fraction(160, 100000), "curv margin")

    # --- 2. Exact zero-float radial integrals ---
    SCALE = 10 ** 200
    N_TERMS = 1200

    def exp_neg_and_ein(z_frac):
        if z_frac == 0:
            return (SCALE, SCALE, 0, 0)
        p = z_frac.numerator
        q = z_frac.denominator
        t_lo = SCALE
        t_hi = SCALE
        exp_lo = SCALE
        exp_hi = SCALE
        ein_lo = 0
        ein_hi = 0
        for j in range(1, N_TERMS + 1):
            qj = q * j
            t_lo = (t_lo * p) // qj
            t_hi = -((-t_hi * p) // qj)
            et_lo = t_lo // j
            et_hi = -((-t_hi) // j)
            if j % 2 == 1:
                exp_lo -= t_hi
                exp_hi -= t_lo
                ein_lo += et_lo
                ein_hi += et_hi
            else:
                exp_lo += t_lo
                exp_hi += t_hi
                ein_lo -= et_hi
                ein_hi -= et_lo
        rem_hi = -((-t_hi * p) // (q * (N_TERMS + 1)))
        req(rem_hi < 10, "Taylor tail")
        return (exp_lo - rem_hi, exp_hi, ein_lo, ein_hi + rem_hi)

    def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
    def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])
    def iv_mul_f(a, f):
        p, q = f.numerator, f.denominator
        if p >= 0:
            return ((a[0] * p) // q, -((-a[1] * p) // q))
        return ((a[1] * p) // q, -((-a[0] * p) // q))

    def moments(r_f, a_f, max_j):
        if r_f == 0:
            return [(0, 0)] * (max_j + 1)
        elo, ehi, _, _ = exp_neg_and_ein(a_f * r_f)
        inv_a = qinv(a_f)
        M = [iv_mul_f((SCALE - ehi, SCALE - elo), inv_a)]
        r_pw = Fraction(1)
        for j in range(1, max_j + 1):
            r_pw *= r_f
            M.append(iv_mul_f(iv_sub(iv_mul_f(M[-1], Fraction(j)), iv_mul_f((elo, ehi), r_pw)), inv_a))
        return M

    def int_exp_ein(r_f, t_f):
        if r_f == 0:
            return (0, 0)
        _, _, e1_lo, e1_hi = exp_neg_and_ein((1 + t_f) * r_f)
        er_lo, er_hi, er_ein_lo, er_ein_hi = exp_neg_and_ein(r_f)
        _, _, et_lo, et_hi = exp_neg_and_ein(t_f * r_f)
        pr_lo = (er_lo * et_lo) // SCALE
        pr_hi = -((-er_hi * et_hi) // SCALE)
        return iv_sub(iv_sub((e1_lo, e1_hi), (er_ein_lo, er_ein_hi)), (pr_lo, pr_hi))

    fact = [1] * 66
    for i in range(1, 66):
        fact[i] = fact[i - 1] * i
    lag_c = [[Fraction((-1) ** j * binom(k + 1, j + 1), fact[j]) for j in range(k + 1)] for k in range(65)]

    cut = [Fraction(v, 100) for v in [0,3,6,10,15,21,29,40,55,72,90,111,140,175,215,265,325,400,500,650,850,1400]]
    phys_ent = [750,645,545,445,350,275,205,140,80,32,-5,-36,-66,-91,-112,-130,-144,-159,-172,-185,-198]
    can_ent  = [267,211,159,110,67,35,8,-14,-30,-45,-54,-62,-69,-75,-79,-83,-87,-90,-92,-96,-100]

    def compute_radial(eps, entries):
        s = 1 - eps
        A = qdiv(s, eps)
        B0 = qdiv(kappa, eps)
        inv_s = qinv(s)
        P_iv = (0, 0)
        I_j = [(0, 0)] * 65
        for idx, ent in enumerate(entries):
            r1, r2 = cut[idx], cut[idx + 1]
            t = 1 + Fraction(ent, 1000)
            inv_t = qinv(t)
            M1_1 = moments(r1, Fraction(1), 65)
            M1_2 = moments(r2, Fraction(1), 65)
            MAt_1 = moments(r1, 1 + A * t * t, 64)
            MAt_2 = moments(r2, 1 + A * t * t, 64)
            MA_1 = moments(r1, 1 + A, 64)
            MA_2 = moments(r2, 1 + A, 64)
            p1 = iv_mul_f(iv_sub(iv_sub(M1_2[0], M1_1[0]), iv_sub(MAt_2[0], MAt_1[0])), 2 * (1 - inv_t))
            p2 = iv_mul_f(iv_sub(M1_2[1], M1_1[1]), B0 * s * (t - 1) * (t - 1))
            dEin_t = iv_sub(int_exp_ein(r2, A * t * t), int_exp_ein(r1, A * t * t))
            dEin_1 = iv_sub(int_exp_ein(r2, A), int_exp_ein(r1, A))
            P_iv = iv_add(P_iv, iv_add(iv_add(p1, p2), iv_sub(dEin_1, dEin_t)))
            c_e1 = (inv_t - 1) * inv_s
            c_At2 = -inv_s * inv_t
            c_A = inv_s
            c_x = B0 * (t - 1)
            for j in range(65):
                term = iv_add(
                    iv_add(iv_mul_f(iv_sub(M1_2[j], M1_1[j]), c_e1), iv_mul_f(iv_sub(MAt_2[j], MAt_1[j]), c_At2)),
                    iv_add(iv_mul_f(iv_sub(MA_2[j], MA_1[j]), c_A), iv_mul_f(iv_sub(M1_2[j + 1], M1_1[j + 1]), c_x)),
                )
                I_j[j] = iv_add(I_j[j], term)
        c_lo, c_hi = [], []
        s_inv_pw = Fraction(1)
        for k in range(65):
            acc = (0, 0)
            for j, cf in enumerate(lag_c[k]):
                acc = iv_add(acc, iv_mul_f(I_j[j], cf))
            acc = iv_mul_f(acc, s_inv_pw)
            s_inv_pw *= inv_s
            lf = 1 + Fraction(acc[0], SCALE)
            hf = 1 + Fraction(acc[1], SCALE)
            req(hf >= lf and hf - lf < Fraction(1, 10 ** 30), "radial width")
            c_lo.append(floor_p(lf, 9))
            c_hi.append(ceil_p(hf, 9))
        P_hi = ceil_p(Fraction(P_iv[1], SCALE), 9)
        chk = sum((k + 1) * floor_int_scale(c_lo[k], 10 ** 9) for k in range(65))
        return c_lo, c_hi, P_hi, chk

    cp_lo, cp_hi, Pp_hi, chk_p = compute_radial(Fraction(11, 100), phys_ent)
    cc_lo, cc_hi, Pc_hi, chk_c = compute_radial(Fraction(8, 100), can_ent)
    req(cp_lo[0] == Fraction(915069328, 10 ** 9) and cp_lo[1] == Fraction(1190057567, 10 ** 9) and Pp_hi == Fraction(18791365, 10 ** 9), "phys radial")
    req(cc_lo[0] == Fraction(875387116, 10 ** 9) and cc_lo[1] == Fraction(1106282541, 10 ** 9) and Pc_hi == Fraction(10057906, 10 ** 9), "can radial")
    req(chk_p == 62831838063629 and chk_c == 8166208070699, "radial checksums")
    req(all(x > 0 for x in cp_lo) and all(x > 0 for x in cc_lo), "all 65 pos")
    req(all(cp_hi[k] <= cp_lo[k] + Fraction(2, 10 ** 9) for k in range(65)), "phys enc 2e-9")
    req(all(cc_hi[k] <= cc_lo[k] + Fraction(2, 10 ** 9) for k in range(65)), "can enc 2e-9")

    # --- 3. Physical compensation (2848 prefixes) & Physical intervals (432) ---
    c_rank = Fraction(313, 500)
    ell = qdiv(3, c_rank)
    a_par = Fraction(3, 2)
    w_mix = Fraction(16, 25)
    B0_p = qdiv(kappa, Fraction(11, 100))
    N_phys = 2848
    S12 = 10 ** 12
    cp_sq = [cp_lo[k] * cp_lo[k] for k in range(65)]
    W_int = []
    w_int_rows = []
    v_fac_int = []
    req_sum = Fraction(0)
    avail_sum = Fraction(0)
    lin_base = Fraction(0)
    c0_p_up = cp_lo[0] + Fraction(2, 10 ** 9)
    req(c0_p_up * ell < 5, "c0*ell < 5")

    prev_pw = [Fraction(0)] * 65
    for i in range(1, N_phys + 1):
        s_i = Fraction(i, 3200)
        a_i = qinv(1 - s_i)
        A_i = a_i + 5
        D_i = A_i + B0_p * ell
        inv_Di = qinv(D_i)
        v_i = B0_p * ell * inv_Di
        v_fac_int.append(ceil_int_scale(1 + v_i * Fraction(1, 9), S12))
        s2 = s_i * s_i
        pw = s_i * s2
        row = []
        Wi_int = 0
        for k in range(1, 65):
            u_ik = (pw - prev_pw[k]) * Fraction(1, k + 1)
            prev_pw[k] = pw
            pw *= s2
            wik_i = floor_int_scale(cp_sq[k] * u_ik * inv_Di, S12)
            row.append(wik_i)
            Wi_int += wik_i
        w_int_rows.append(row)
        W_int.append(Wi_int)
        Wi = Fraction(Wi_int, S12)
        Qi = max(Fraction(48, 10) * (1 - v_i * Fraction(1, 2)) + 3,
                 Fraction(48, 10) * (Fraction(1, 2) - Fraction(3, 8) * v_i) + Fraction(3, 4) * v_i + Fraction(9, 2))
        Ji = ((A_i * cp_lo[0] + 5 * B0_p) * inv_Di) ** 2
        req_sum += ceil_p(B0_p * Wi * Qi, 12)
        avail_sum += floor_p(Ji * Fraction(1, 3200), 12)
        req(req_sum <= avail_sum, f"prefix {i}")
        lin_base += floor_p(((5 - c0_p_up * ell) ** 2) * Fraction(1, 3200) * inv_Di, 12)

    req(Fraction(82333710, 10 ** 8) < req_sum < Fraction(82333711, 10 ** 8), "req_sum")
    req(Fraction(86794322, 10 ** 8) < avail_sum < Fraction(86794323, 10 ** 8), "avail_sum")
    gamma_hi = Fraction(577216, 10 ** 6)
    phys_base = (3 + c_rank) * log_lo(6) - 5 * c_rank - 3 * (gamma_hi + Pp_hi) + c_rank * lin_base
    req(phys_base > Fraction(159139, 10 ** 5), "phys_base")

    sum_W_int = sum(W_int)
    inv_w_mix = qinv(w_mix)

    def H_phys_lo(t_f):
        t2 = t_f * t_f
        tpows = []
        pw = t2
        for _ in range(64):
            tpows.append(floor_int_scale(pw, S12))
            pw *= t2
        omt = 1 - t_f
        tot_H = 0
        for i in range(N_phys):
            Wi = W_int[i]
            if Wi == 0:
                continue
            sub = -((-v_fac_int[i] * omt.numerator) // omt.denominator)
            Yi = S12 - sub
            if Yi <= 0:
                tot_H += (-49 * Wi) // 200
            else:
                row = w_int_rows[i]
                Fi = 0
                for k in range(64):
                    Fi += (row[k] * tpows[k]) // S12
                num = Wi * (200 * Fi * Yi * Yi + 140 * Fi * Yi * S12 - 49 * Wi * S12 * S12)
                den = 100 * S12 * S12 * (2 * Wi + Fi)
                tot_H += num // den
        return Fraction(3 * sum_W_int + 6 * tot_H, S12)

    def rho_f(t): return (5 - 3 * t * t - 2 * t * t * t) * Fraction(1, 6)
    def J_f(y): return Fraction(74, 100) * y - Fraction(30, 100) * y * y
    def D_f(t):
        u = 1 - t * t
        return u + Fraction(4, 3) * u * u

    phys_cells = [0]
    phys_min = [None]
    target_phys = Fraction(54325, 10 ** 5)

    def check_phys(l, h):
        val = H_phys_lo(l) + J_f(rho_f(h)) * inv_w_mix - Fraction(61, 1000) * D_f(l)
        if val >= target_phys:
            phys_cells[0] += 1
            if phys_min[0] is None or val < phys_min[0]:
                phys_min[0] = val
            return
        mid = (l + h) * Fraction(1, 2)
        check_phys(l, mid)
        check_phys(mid, h)

    check_phys(Fraction(0), Fraction(1))
    req(phys_cells[0] == 432 and phys_min[0] >= target_phys, "phys 432")

    # --- 4. Canonical increments (2944) & Spectral intervals (2020) ---
    B0_c = qdiv(kappa, Fraction(8, 100))
    l_can = Fraction(7, 2)
    inv_l_can = qinv(l_can)
    N_can = 2944
    m_c, u_c, p_c = Fraction(7, 10), Fraction(2, 10), Fraction(21, 10)
    cc_sq = [cc_lo[k] * cc_lo[k] for k in range(65)]
    A_p = Fraction(0)
    F_p = Fraction(0)
    Av_n = Fraction(0)
    Fv_n = Fraction(0)
    can_loss = Fraction(0)
    can_lin = Fraction(0)
    c0_c_up = cc_lo[0] + Fraction(2, 10 ** 9)

    prev_pw = [Fraction(0)] * 65
    for i in range(1, N_can + 1):
        s_i = Fraction(i, 3200)
        a_i = qinv(1 - s_i)
        D_i = a_i + 4 + B0_c * l_can
        inv_Di = qinv(D_i)
        nu_i = (1 + B0_c) * l_can * inv_Di
        s2 = s_i * s_i
        pw = s_i * s2
        Wi = Fraction(0)
        wi1 = Fraction(0)
        for k in range(1, 65):
            u_ik = (pw - prev_pw[k]) * Fraction(1, k + 1)
            prev_pw[k] = pw
            pw *= s2
            wik = floor_p(cc_sq[k] * u_ik * inv_Di, 12)
            if k == 1:
                wi1 = wik
            Wi += wik
        Ei = 2 * u_c * wi1
        Aip = 2 * m_c * Wi - Ei
        req(Aip >= 0, "A_i' >= 0")
        Fip = 2 * p_c * Ei
        A_p += Aip
        F_p += Fip
        Av_n += Aip * nu_i
        Fv_n += Fip * nu_i
        can_loss += 3 * m_c * m_c * Wi + 6 * u_c * u_c * wi1 + p_c * p_c * Ei
        can_lin += qdiv(((1 - c0_c_up) * ell + a_par - 1) ** 2, a_i + a_par - 1 + (1 + B0_c) * ell)

    v_can = qdiv(Av_n, A_p)
    vp_can = qdiv(Fv_n, F_p)
    req(Fraction(857258, 10 ** 7) < A_p < Fraction(857259, 10 ** 7), "A'")
    req(Fraction(451221, 10 ** 7) < F_p < Fraction(451222, 10 ** 7), "F'")
    req(Fraction(68841, 10 ** 5) < v_can < Fraction(68842, 10 ** 5), "v")
    req(Fraction(74958, 10 ** 5) < vp_can < Fraction(74959, 10 ** 5), "v'")
    req(qdiv(1 - w_mix, w_mix) * 6 * Fraction(2, 5) * F_p < Fraction(61, 1000), "D payment")
    can_const = c_rank * (log_lo(a_par) - a_par + 1) - 3 * Pc_hi - can_loss + c_rank * Fraction(1, 3200) * can_lin
    req(can_const > Fraction(-211339, 10 ** 6), "can_const")

    P_price = [(5,3981),(6,4182),(7,4364),(8,4538),(9,4685),(10,4808),(12,5022),(14,5200),(16,5349),(20,5578),(24,5741),(32,5929),(40,6000)]

    def Z_price_up(z):
        zq = sqrt_up(sqrt_up(z))
        best = Fraction(0)
        for j, k in P_price:
            val = Fraction(k, 1000) * (zq ** j)
            if val > best:
                best = val
        return best

    c91_3 = Fraction(91, 100) ** 3
    inv_91 = Fraction(100, 91)

    def f_upper(x):
        lo, hi = 800000, 1028000
        rc = Fraction(15, 1000) * ((1 - x) ** 3)
        while lo < hi:
            mid = (lo + hi) // 2
            z = Fraction(mid, 10 ** 6)
            if x * z + rc <= c91_3 * (1 + 3 * log_lo(z * inv_91)):
                hi = mid
            else:
                lo = mid + 1
        za = Fraction(lo, 10 ** 6)
        req(x * za + rc <= c91_3 * (1 + 3 * log_lo(za * inv_91)), "f_upper")
        return za

    req(f_upper(Fraction(1)) <= Fraction(1028, 1000), "f(1) <= 1.028")
    req(qdiv(Fraction(15, 1000), Fraction(1028, 1000) ** 3) > Fraction(1, 80), "1/80 budget")

    def C_lower(x):
        if x == 0:
            return Fraction(-211339, 10 ** 6)
        lam = qdiv(a_par * x, 1 - x)
        r = lam * inv_l_can
        vs = Fraction(68842, 10 ** 5) if r > 1 else Fraction(68841, 10 ** 5)
        vps = Fraction(74959, 10 ** 5) if r > 1 else Fraction(74958, 10 ** 5)
        d1 = sqrt_up(1 + vs * (r - 1))
        d2 = sqrt_up(sqrt_up(1 + vps * (r - 1)))
        return Fraction(-211339, 10 ** 6) + c_rank * (
            -log_hi(1 - x) + Fraction(857258, 10 ** 7) * qdiv(lam, d1)
            + Fraction(451221, 10 ** 7) * min(6 * x, qdiv(lam, d2))
        )

    spec_cells = [0]
    spec_min = [None]
    target_spec = Fraction(-1795, 10 ** 4)

    def check_spec(l, h):
        val = (1 - w_mix) * C_lower(l) - c_rank * h * Fraction(1, 3) * Z_price_up(f_upper(h))
        if val >= target_spec:
            spec_cells[0] += 1
            if spec_min[0] is None or val < spec_min[0]:
                spec_min[0] = val
            return
        mid = (l + h) * Fraction(1, 2)
        check_spec(l, mid)
        check_spec(mid, h)

    check_spec(Fraction(0), Fraction(1))
    req(spec_cells[0] == 2020 and spec_min[0] >= target_spec, "spec 2020")

    # --- 5. Packet grid (114,456 nodes) & analytic interpolation ---
    fact_lhi = {}
    def log_fact_hi(n):
        if n in fact_lhi:
            return fact_lhi[n]
        s = Fraction(0)
        for k in range(2, n + 1):
            s += log_hi(k)
        fact_lhi[n] = s
        return s

    b_plus = [None] * 513
    m_plus = [None] * 513
    for j in range(1, 513):
        u = Fraction(256, j)
        t = u + 128
        inv_t = qinv(t)
        n = t.numerator // t.denominator
        psi_t_lo = log_lo(t) + Fraction(1, 2) * inv_t - Fraction(1, 8) * inv_t * inv_t
        psi_t_hi = log_hi(t) + Fraction(1, 2) * inv_t
        sh_psi = sum(qinv(u + k) for k in range(1, 129))
        psi_u_lo = psi_t_lo - sh_psi
        psi_u_hi = psi_t_hi - sh_psi
        lg_t_hi = log_fact_hi(n) + (t + Fraction(1, 2)) * log_hi(t) - t - (n + Fraction(1, 2)) * log_lo(n) + n
        sh_lg = sum(log_lo(u + k) for k in range(1, 129))
        lg_u_hi = lg_t_hi - sh_lg
        b_plus[j] = ceil_p(psi_u_hi - 1 - log_lo(u), 12)
        m_plus[j] = ceil_p(u + lg_u_hi - u * psi_u_lo, 12)

    y_nodes = [Fraction(k, 300) for k in range(251)]
    J_y = [J_f(y) for y in y_nodes]
    thresh_j = [None] + [m_plus[j] + Fraction(8, 100) * Fraction(256, j) for j in range(1, 513)]
    req(all(thresh_j[j] >= thresh_j[j + 1] for j in range(1, 512)), "thresh_j dec")

    max_node = None
    node_cnt = 0
    for zi in range(800, 1028):
        z_lo = Fraction(zi, 1000)
        z_hi = Fraction(zi + 1, 1000)
        z_mid = (z_lo + z_hi) * Fraction(1, 2)
        ratio = qdiv(Fraction(8, 10), z_hi)
        eta_lo = max(Fraction(389, 1000), Fraction(1, 2) * ratio * sqrt_dn(ratio))
        zmq = sqrt_dn(sqrt_dn(z_mid))
        jp, kp = max(P_price, key=lambda jk: Fraction(jk[1], 1000) * (zmq ** jk[0]))
        for z in (z_lo, z_hi):
            zq_dn = sqrt_dn(sqrt_dn(z))
            Z_ch = floor_p(Fraction(kp, 1000) * (zq_dn ** jp), 12)
            l2z2 = log_hi(2 * z * z)
            inv_z2 = qinv(z * z)
            for yi, y in enumerate(y_nodes):
                node_cnt += 1
                omey = 1 - eta_lo * y
                sy = 3 * (1 - y) * inv_z2 * qinv(omey)
                tr = qdiv(Z_ch, sy)
                lo_j, hi_j = 1, 512
                while lo_j < hi_j:
                    mj = (lo_j + hi_j) // 2
                    if thresh_j[mj] <= tr:
                        hi_j = mj
                    else:
                        lo_j = mj + 1
                js = lo_j
                Ev = Z_ch - m_plus[js] * sy
                d_st = min(Fraction(2, 5), qdiv(Fraction(8, 100), Ev)) if Ev > 0 else Fraction(2, 5)
                val = l2z2 + Fraction(8, 100) * log_hi(d_st) + log_hi(omey) + J_y[yi] + b_plus[js] - Ev * d_st
                if max_node is None or val > max_node:
                    max_node = val

    interp_err = Fraction(50, 8 * 300 * 300) + Fraction(330, 8 * 800 * 800)
    pkt_hi = max_node + interp_err
    req(node_cnt == 114456 and max_node < Fraction(-5178033, 10 ** 7) and pkt_hi < Fraction(-5176, 10 ** 4), "packet 114456")

    # Analytic 2nd-derivative bounds (-50 in y, -330 in log z)
    max_qy_sq = qdiv(1 - Fraction(389, 1000), Fraction(1, 6) * (1 - Fraction(389, 1000) * Fraction(5, 6))) ** 2
    max_qyy = qdiv(Fraction(1, 2), Fraction(1, 6) * Fraction(7, 12) ** 2)
    req(Fraction(36, 49) + Fraction(3, 5) + max_qy_sq + max_qyy < 50, "y 2nd deriv < 50")
    req(6 * (Fraction(1028, 1000) ** 10) < 8 and 4 + Fraction(2, 5) * 600 * (Fraction(1028, 1000) ** 10) < 330, "z 2nd deriv < 330")

    final_gap = (Fraction(16, 25) * Fraction(21346, 10 ** 4)
                 - Fraction(9, 25) * 3 * (1 + gamma_hi)
                 - Fraction(1795, 10 ** 4)
                 + Fraction(5176, 10 ** 4))
    req(final_gap == Fraction(5317, 6250000) and final_gap > Fraction(1, 1250), "final gap")

    return {
        "phys_checksum": chk_p,
        "can_checksum": chk_c,
        "phys_prefixes": N_phys,
        "phys_cells": phys_cells[0],
        "can_increments": N_can,
        "spec_cells": spec_cells[0],
        "packet_nodes": node_cnt,
        "final_gap": str(final_gap),
        "verdict": "UNCONDITIONAL_PASS",
    }




if __name__ == "__main__":
    print(json.dumps(verify_V02_W6_01(), indent=2, sort_keys=True))
