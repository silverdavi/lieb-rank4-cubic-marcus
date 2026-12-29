#!/usr/bin/env python3
"""Zero-float verifier for Theorem 3 (b <= 6 modulus, b = 7 signed) and controls."""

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



def verify_V03_W6_10():
    def cycle_type(p):
        n = len(p)
        seen = [False] * n
        cyc = []
        for i in range(n):
            if not seen[i]:
                cur = i
                ln = 0
                while not seen[cur]:
                    seen[cur] = True
                    cur = p[cur]
                    ln += 1
                if ln > 1:
                    cyc.append(ln)
        cyc.sort(reverse=True)
        return tuple(cyc)

    c6 = Counter(cycle_type(p) for p in itertools.permutations(range(6)))
    c7 = Counter(cycle_type(p) for p in itertools.permutations(range(7)))
    req(dict(c6) == {():1, (2,):15, (3,):40, (2,2):45, (4,):90, (3,2):120, (5,):144, (2,2,2):15, (4,2):90, (3,3):40, (6,):120}, "S6 counts")
    req(dict(c7) == {():1, (2,):21, (3,):70, (2,2):105, (4,):210, (3,2):420, (5,):504, (2,2,2):105, (4,2):630, (3,3):280, (6,):840, (3,2,2):210, (4,3):420, (5,2):504, (7,):720}, "S7 counts")

    # §2.1 Exact 4-cycle SOS identity for Eq. (6)
    edges6 = list(itertools.combinations(range(6), 2))
    eidx = {e: i for i, e in enumerate(edges6)}
    Q_diff = [[Fraction(0)] * 15 for _ in range(15)]
    for T in (t for t in itertools.combinations(range(6), 3) if 0 in t):
        Tc = tuple(i for i in range(6) if i not in T)
        eT = [eidx[tuple(sorted(e))] for e in itertools.combinations(T, 2)]
        eTc = [eidx[tuple(sorted(e))] for e in itertools.combinations(Tc, 2)]
        for grp in (eT, eTc):
            for i in grp:
                Q_diff[i][i] += Fraction(2, 3)
                for j in grp:
                    Q_diff[i][j] -= Fraction(2, 9)
        for i in eT:
            for j in eT: Q_diff[i][j] -= Fraction(1, 9)
            for j in eTc: Q_diff[i][j] += Fraction(1, 9)
        for i in eTc:
            for j in eT: Q_diff[i][j] += Fraction(1, 9)
            for j in eTc: Q_diff[i][j] -= Fraction(1, 9)
    Q_c4 = [[Fraction(0)] * 15 for _ in range(15)]
    for v0, v1, v2, v3 in itertools.combinations(range(6), 4):
        for cyc in ((v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)):
            es = [eidx[tuple(sorted((cyc[k], cyc[(k + 1) % 4])))] for k in range(4)]
            for a, sa in zip(es, (1, -1, 1, -1)):
                for b, sb in zip(es, (1, -1, 1, -1)):
                    Q_c4[a][b] += sa * sb
    for i in range(15):
        for j in range(15):
            req(Q_diff[i][j] == Fraction(1, 9) * Q_c4[i][j], "Eq (6) 4-cycle SOS")

    # §2.2 Eq. (8) small-overlap rational bounds
    req(39 * 10000 ** 2 < 62450 ** 2 and 3 * 10000 ** 2 < 17321 ** 2, "sqrt bounds")
    req((Fraction(62450, 10000) + 2 * Fraction(17321, 10000)) * Fraction(1, 6) < Fraction(13, 8), "x <= 13/8 sqrt(w)")
    req(29 * 29 > 64 * 13, "H >= 9w/8")
    req(Fraction(3, 5) < Fraction(775, 1000) ** 2 and Fraction(1, 3) < Fraction(57736, 100000) ** 2 and Fraction(3, 10) < Fraction(54773, 100000) ** 2, "sub1 sqrts")
    req(Fraction(57736, 100000) + Fraction(3, 48) * Fraction(54773, 100000) < Fraction(612, 1000), "sub1 c")
    req(Fraction(3, 20) + Fraction(612, 1000) * Fraction(775, 1000) < Fraction(5, 8), "sub1 contra")
    req(Fraction(57736, 100000) + Fraction(13, 192) * Fraction(54773, 100000) < Fraction(615, 1000), "sub2 c")
    max_f8 = Fraction(3, 10) + qdiv(Fraction(615, 1000) ** 2, Fraction(3, 2))
    req(max_f8 == Fraction(11043, 20000) and max_f8 < Fraction(19, 32), "sub2 contra")

    # §3 Odd-cycle inequality: 121(a^2+b^2+c^2)^3 - 27(5abc + 2(a^3+b^3+c^3))^2 >= 0 (25 positive monomials!)
    def pmul3(p, q):
        out = {}
        for e1, c1 in p.items():
            for e2, c2 in q.items():
                e = (e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2])
                out[e] = out.get(e, 0) + c1 * c2
        return {k: v for k, v in out.items() if v != 0}
    def padd3(p, q, s=1):
        out = dict(p)
        for e, c in q.items():
            out[e] = out.get(e, 0) + s * c
        return {k: v for k, v in out.items() if v != 0}
    cp3, up3, vp3 = {(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}
    ap3 = padd3(padd3(cp3, up3), vp3)
    bp3 = padd3(cp3, up3)
    s2p = padd3(padd3(pmul3(ap3, ap3), pmul3(bp3, bp3)), pmul3(cp3, cp3))
    s2p3 = pmul3(pmul3(s2p, s2p), s2p)
    lin3 = padd3({k: 5 * v for k, v in pmul3(pmul3(ap3, bp3), cp3).items()},
                 padd3(padd3(pmul3(pmul3(ap3, ap3), ap3), pmul3(pmul3(bp3, bp3), bp3)), pmul3(pmul3(cp3, cp3), cp3)), 2)
    P_odd = padd3({k: 121 * v for k, v in s2p3.items()}, {k: 27 * v for k, v in pmul3(lin3, lin3).items()}, -1)
    req(len(P_odd) == 25 and min(P_odd.values()) == 13, "odd-cycle 25 pos monomials")

    # §4.1 kappa caps
    req(13 * 10000 ** 2 < 36056 ** 2 and 3 * 10000 ** 2 > 17320 ** 2, "kappa1 sqrts")
    req(qdiv(5 * Fraction(36056, 10000) + 1, 12 * Fraction(17320, 10000)) < Fraction(23, 25), "kappa 23/25")
    req(625 * 5 < 56 * 56, "kappa 81/100")

    # §4.2 Full b=6 vertex certificate replay (both 5066 minimal cover & 5092 memo superset!)
    c_val = Fraction(41, 14)
    D_sc = 10 ** 6
    Z_mesh = sorted(set([Fraction(i, 24) for i in range(25)] + [Fraction(i, 200) for i in range(130, 143)]))

    def build_b6_verts(include_le_gint):
        verts = set()
        for si in range(len(Z_mesh) - 1):
            l, r = Z_mesh[si], Z_mesh[si + 1]
            A = Fraction(-100) if l == 0 else 7 + 6 * qinv(l * l) - 5 * qinv(l ** 4)
            for g_reg in range(3):
                kappa = (Fraction(1), Fraction(23, 25), Fraction(81, 100))[g_reg]
                d0 = Fraction(3, 10) if (g_reg == 0 and r <= Fraction(1, 4)) else Fraction(0)
                u_min = d0 * Fraction(1, 3)
                raw_u = [Fraction(k) for k in range(9)] + [Fraction(1, 10), Fraction(3, 10)]
                bp = (8 - A) * Fraction(1, 2)
                if u_min <= bp <= 8:
                    raw_u.append(bp)
                u_mesh = sorted(set(u for u in raw_u if u_min <= u <= 8))
                E_vals = []
                for ui in range(len(u_mesh)):
                    em = Fraction(0)
                    for adj in (ui - 1, ui):
                        if 0 <= adj < len(u_mesh) - 1:
                            du = u_mesh[adj + 1] - u_mesh[adj]
                            fac = Fraction(9, 4) if (d0 > 0 and u_mesh[adj + 1] <= d0) else Fraction(1)
                            es = du * du * fac * Fraction(1, 4)
                            if es > em:
                                em = es
                    E_vals.append(em)
                for z in (l, r):
                    if l == 0:
                        mz = Fraction(0)
                        hv = qinv(r * r)
                    else:
                        mz = z * z - (r - l) * (r - l) * Fraction(1, 4)
                        mid = (l + r) * Fraction(1, 2)
                        hv = (3 * mid - 2 * z) * qinv(mid ** 3)
                    l_fac = qdiv(7 * l * l, 1 + 7 * l * l)
                    for ui, u in enumerate(u_mesh):
                        b0 = max(Fraction(0), d0 - u)
                        mx = max(Fraction(0), 8 - u + b0 * Fraction(1, 2), A + u)
                        a0 = 7 + u + b0 + c_val * mz * (mx * mx - E_vals[ui])
                        if g_reg == 0:
                            gl = [Fraction(0), Fraction(1, 4)]
                        elif g_reg == 1:
                            gl = [Fraction(1, 4), Fraction(3, 4)]
                        else:
                            gi = (a0 + Fraction(6, 5) * u) * Fraction(1, 14)
                            gl = [Fraction(3, 4), gi] if (include_le_gint or gi > Fraction(3, 4)) else [Fraction(3, 4)]
                        for g in gl:
                            P0 = 1 + g
                            sv = 7 * P0 + u + b0
                            tv = a0 + 7 * g
                            Lv = sv + tv * Fraction(1, 3) - Fraction(15, 2) * P0 - 20 * kappa * z + Fraction(3, 5) * (l_fac * u - 2 * b0)
                            verts.add((
                                ceil_int_scale(P0, D_sc), ceil_int_scale(z, D_sc),
                                floor_int_scale(sv, D_sc), floor_int_scale(tv, D_sc),
                                ceil_int_scale(u, D_sc), floor_int_scale(Lv, D_sc), floor_int_scale(hv, D_sc),
                            ))
        return sorted(verts)

    v_min_cov = build_b6_verts(False)
    v_full = build_b6_verts(True)
    req(len(v_min_cov) == 5066 and len(v_full) == 5092 and set(v_min_cov).issubset(set(v_full)), "5066 subset 5092")
    min_L = min(v[5] for v in v_full)
    min_ray_v = min(14 * v[2] + 7 * v[3] - 135 * v[0] - 132 * v[1] for v in v_full)
    req(min_L == 373648 and min_ray_v == 9499956 and min(v[6] for v in v_full) > 0, "b6 linear checks")
    req(2 * 7 * 7 + (21 * 21) // 3 - 135 == 110, "ray-ray 110")

    nv = len(v_full)
    Ps = [v[0] for v in v_full]; Zs = [v[1] for v in v_full]; Ss = [v[2] for v in v_full]
    Ts = [v[3] for v in v_full]; Us = [v[4] for v in v_full]; Ls = [v[5] for v in v_full]; Hs = [v[6] for v in v_full]
    min_F = None
    for i in range(nv):
        p, z, s, t, u, l, h = v_full[i]
        cP = -2025 * p - 1980 * z; cZ = -1980 * p - 600 * z; cS = 30 * s; cT = 5 * t
        cU = -63 * D_sc; cL = 15 * h; cH = 15 * l; c0 = -63 * u * D_sc
        for j in range(i, nv):
            val = cP * Ps[j] + cZ * Zs[j] + cS * Ss[j] + cT * Ts[j] + cU * Us[j] + cL * Ls[j] + cH * Hs[j] + c0
            if min_F is None or val < min_F:
                min_F = val
    req(min_F == 32591497289820, f"b6 min_F {min_F}")

    # §5-6 Seven-block signed certificates (m=9/20 and m=1/2)
    cost17 = qdiv(Fraction(27, 32) ** 2, 4 * Fraction(19, 28) * c_val)
    req(cost17 == Fraction(35721, 398848) and cost17 < Fraction(9, 100), "Eq (17)")

    def bernstein(poly, deg, l, r):
        out = []
        for i in range(deg + 1):
            tot = Fraction(0)
            for k in range(deg + 1):
                for j in range(min(i, k) + 1):
                    tot += poly[k] * binom(k, j) * (l ** (k - j)) * ((r - l) ** j) * Fraction(binom(i, j), binom(deg, j))
            out.append(tot)
        return out

    d5, d3, d1 = 3 - Fraction(18, 100), 3 + Fraction(9, 14) - Fraction(9, 100), 3 + Fraction(9, 7)
    cfgs = [
        ("9/20", Fraction(9, 20), Fraction(119), Fraction(108), Fraction(2, 9), Fraction(41, 250),
         {5: Fraction(143, 500), 3: Fraction(119, 500), 1: Fraction(9, 100)},
         {5: Fraction(75248, 16605), 3: Fraction(55094, 16605), 1: Fraction(8893, 5535)},
         {5: d5, 3: d3, 1: d1}, [(183, 2871), (325, 356), (7265, 859)]),
        ("1/2", Fraction(1, 2), Fraction(122), Fraction(702, 5), Fraction(2133, 10000), Fraction(173, 1000),
         {5: Fraction(131, 200), 3: Fraction(133, 500), 1: Fraction(1, 200)},
         {5: Fraction(10029, 2050), 3: Fraction(17647, 5125), 1: Fraction(6119, 4100)},
         {5: Fraction(22, 5), 3: Fraction(22, 5), 1: Fraction(22, 5)}, [(43, 5153), (133, 140), (9394, 394)]),
    ]
    for nm, m, sp, jp, ap, bp, al, be, bud, exp_fl in cfgs:
        req((210 - sp) - 420 * (m ** 3) > 0, "C4 coeff > 0")
        for n in (5, 3, 1):
            qn = 4 * c_val * (al[n] * min(m, Fraction(1, n)) + be[n] * m * m * Fraction(1, n))
            req(qn <= bud[n], f"budget {nm} n={n}")
        An = {n: c_val * (4 * al[n] - 2 * al[n] ** 2) for n in (5, 3, 1)}
        Cn = {n: c_val * (28 * be[n] - 2 * be[n] ** 2 - 4 * al[n] * be[n]) for n in (5, 3, 1)}
        Fn = {n: c_val * (28 * al[n] + 4 * be[n] - 4 * al[n] * be[n] - 2 * al[n] ** 2) for n in (5, 3, 1)}
        Ln = {n: 2 * c_val * be[n] ** 2 for n in (5, 3, 1)}
        inv_a = qinv(ap)
        inv_b = qinv(bp)
        for ci, (u, v) in enumerate([(Fraction(0), Fraction(0)), (m * m, Fraction(0)), (m * m, m * m)]):
            X = An[5] + 7 * (u + v) * An[3] + 49 * u * v * An[1] - (168 - sp) * (u + v) * Fraction(1, 2) + (238 - jp) * u * v
            Y = Fn[5] + 7 * (u + v) * Fn[3] + 49 * u * v * Fn[1] - 70 - 210 * (u + v) - 630 * u * v
            Z = Cn[5] + 7 * (u + v) * Cn[3] + 49 * u * v * Cn[1] - sp - 252 * ap - (1750 + 612 * bp + 252 * inv_a - jp) * (u + v) * Fraction(1, 2) - 612 * u * v * inv_b
            L = Ln[5] + 7 * (u + v) * Ln[3] + 49 * u * v * Ln[1]
            req(Z > 0 and L > 0, f"Z>0 critical check {nm} corner {ci}")
            p_pos = [X, Y + m * min(Z - m * L, Fraction(0)), max(Z - m * L, Fraction(0))]
            p_neg = [X, -Y, Z, L]
            mp, mn = None, None
            for sub in range(32):
                lo, hi = m * Fraction(sub, 32), m * Fraction(sub + 1, 32)
                b_p = min(bernstein(p_pos, 2, lo, hi))
                b_n = min(bernstein(p_neg, 3, lo, hi))
                if mp is None or b_p < mp: mp = b_p
                if mn is None or b_n < mn: mn = b_n
            req((floor_int_scale(mp, 1000), floor_int_scale(mn, 1000)) == exp_fl[ci], f"Bernstein {nm} corner {ci}")

    # Eq. (21) heterogeneous half-cap [9/25, 1/2]
    r_lo = Fraction(9, 25)
    m_hi = Fraction(1, 2)
    req(12 - Fraction(49, 10) * qdiv(m_hi + r_lo, 2 * r_lo) > 0, "Eq (21) slope")
    sl21 = 12 * r_lo * r_lo - qdiv(Fraction(9, 16), c_val) - Fraction(7, 10) * (1 + 7 * r_lo * r_lo)
    req(sl21 == Fraction(28789, 1025000), "Eq (21) slack")

    return {
        "S6_S7_counts": [720, 5040],
        "odd_cycle_25_pos_monomials": True,
        "b6_vertices_full_vs_min": [len(v_full), len(v_min_cov)],
        "b6_pairs_checked": (nv * (nv + 1)) // 2,
        "b6_min_15e12_F": min_F,
        "b7_all_6_corners_Z_gt_0": True,
        "b7_12_Bernstein_exact_match": True,
        "eq21_slack": str(sl21),
        "verdict": "UNCONDITIONAL_PASS",
    }



def verify_V04_CONTROLS():
    fact = [1] * 12
    for i in range(1, 12):
        fact[i] = fact[i - 1] * i

    def fnorm2(poly):
        s = Fraction(0)
        for exp, c in poly.items():
            m = 1
            for e in exp:
                m *= fact[e]
            s += c * c * m
        return s

    def pmul(p1, p2):
        out = {}
        for e1, c1 in p1.items():
            for e2, c2 in p2.items():
                e = tuple(a + b for a, b in zip(e1, e2))
                out[e] = out.get(e, Fraction(0)) + c1 * c2
        return {k: v for k, v in out.items() if v != 0}

    def pip(p1, p2):
        s = Fraction(0)
        for e, c1 in p1.items():
            if e in p2:
                m = 1
                for k in e:
                    m *= fact[k]
                s += c1 * p2[e] * m
        return s

    def padd(p1, p2):
        out = dict(p1)
        for e, c in p2.items():
            out[e] = out.get(e, Fraction(0)) + c
        return {k: v for k, v in out.items() if v != 0}

    def eval_bath(Bs, av, Db, Vb):
        H2 = [Fraction(1), Vb, Vb ** 2 * (2 + Fraction(18, Db)),
              Vb ** 3 * (6 + Fraction(162, Db) + Fraction(1512, Db * Db))]
        B0, B1, B2 = Bs
        a0, a1, a2 = av
        T0 = pmul(pmul(B0, B1), B2)
        T1 = padd(padd({k: v * a2 for k, v in pmul(B0, B1).items()},
                       {k: v * a1 for k, v in pmul(B0, B2).items()}),
                  {k: v * a0 for k, v in pmul(B1, B2).items()})
        T2 = padd(padd({k: v * (a1 * a2) for k, v in B0.items()},
                       {k: v * (a0 * a2) for k, v in B1.items()}),
                  {k: v * (a0 * a1) for k, v in B2.items()})
        P = fnorm2(T0) * H2[0] + fnorm2(T1) * H2[1] + fnorm2(T2) * H2[2] + (a0 * a1 * a2) ** 2 * H2[3]
        M = [[pip(Bs[i], Bs[j]) + av[i] * av[j] * Vb for j in range(3)] for i in range(3)]
        perM = (M[0][0] * (M[1][1] * M[2][2] + M[1][2] * M[2][1])
                + M[0][1] * (M[1][0] * M[2][2] + M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] + M[1][1] * M[2][0]))
        P12 = (fnorm2(pmul(B0, B1)) * H2[0]
               + fnorm2(padd({k: v * a1 for k, v in B0.items()}, {k: v * a0 for k, v in B1.items()})) * H2[1]
               + (a0 * a1) ** 2 * H2[2])
        res12 = P12 - M[0][0] * M[1][1] - 7 * M[0][1] * M[0][1]
        return P - perM, res12

    def bcub(row, sc=Fraction(1)):
        return {(3 - k, k): Fraction(row[k]) * sc for k in range(4) if row[k] != 0}

    d_C4, r_C4 = eval_bath([bcub((2, 0, -1, 1), 204), bcub((0, 2, 0, -2), 204), bcub((0, -2, 2, -1), 204)],
                           [Fraction(1)] * 3, 127694329, Fraction(6 * 127694329))
    req(d_C4 == -193144804114529228688 and r_C4 == -3517462107411297552, "C4")

    L1 = {(0, 1, 0, 0): Fraction(1), (0, 0, 1, 0): Fraction(-1)}
    L2 = {(0, 0, 1, 0): Fraction(1), (0, 0, 0, 1): Fraction(-1)}
    L3 = {(0, 0, 0, 1): Fraction(1), (0, 1, 0, 0): Fraction(-1)}
    Uv = {(1, 0, 0, 0): Fraction(120)}
    d_NS3, r_NS3 = eval_bath([pmul(Uv, pmul(L2, L3)), pmul(Uv, pmul(L3, L1)), pmul(Uv, pmul(L1, L2))],
                             [Fraction(1)] * 3, 614400, Fraction(6 * 614400))
    req(d_NS3 == -50680509235200 and r_NS3 == -80881614028800, "NS3-B")

    nw = 1024
    d_W46, r_W46 = eval_bath([bcub((1, 0, 0, 0)), bcub((0, 1, 1, 1), Fraction(1, nw)), bcub((0, -1, -1, 1), Fraction(1, nw))],
                             [Fraction(210, nw), Fraction(1), Fraction(1)], nw ** 6, Fraction(1))
    req(d_W46 == Fraction(-1050090028985540173413340357342323, 43556142965880123323311949751266331066368), "W46B_A02 diff")
    req(r_W46 == Fraction(-38112126177788540386407, 151115727451828646838272), "W46B_A02 res12")

    # AD(H) failure: 3 I_3 - J_3 -> per = 12 < 16 = per(|A|)
    A_ad = [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]
    per_ad = sum(A_ad[0][p[0]] * A_ad[1][p[1]] * A_ad[2][p[2]] for p in itertools.permutations(range(3)))
    per_ad_abs = sum(abs(A_ad[0][p[0]] * A_ad[1][p[1]] * A_ad[2][p[2]]) for p in itertools.permutations(range(3)))
    req(per_ad == 12 and per_ad_abs == 16, "AD failure")

    # Pure-cube trine & Drury & W6_05 §8 frustrated 6-cycles
    P_trine = Fraction(fact[9] + 81 * fact[7] * fact[2] + 729 * fact[5] * fact[4] + 729 * fact[3] * fact[6], 64 * 64 * 216)
    req(P_trine == Fraction(465, 64), "trine P")
    req(1 + Fraction(3, 64) - Fraction(2, 512) == Fraction(267, 256), "trine signed")
    req(1 + Fraction(3, 64) + Fraction(2, 512) == Fraction(269, 256), "trine mod")
    req(Fraction(45) < Fraction(6185, 128), "Drury")

    return {
        "C4_gap": int(d_C4),
        "NS3B_gap": int(d_NS3),
        "W46B_A02_gap": str(d_W46),
        "AD_3I3_minus_J3": [per_ad, per_ad_abs],
        "trine": [str(P_trine), "267/256", "269/256"],
        "verdict": "PASS",
    }




if __name__ == "__main__":
    res = {"modulus_b6_and_b7": verify_V03_W6_10(), "controls": verify_V04_CONTROLS()}
    print(json.dumps(res, indent=2, sort_keys=True))
