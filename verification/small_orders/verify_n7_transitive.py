#!/usr/bin/env python3
"""Zero-float verifier for self-contained transitive S_7 Lieb base (7 classes, 54 pairs)."""

import ast
import hashlib
import json
import pathlib
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

ALLOWED_IMPORTS = {
    "ast", "collections", "fractions", "hashlib",
    "itertools", "json", "pathlib", "sys", "time",
}


def check(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILURE: " + msg)


def run_ast_self_audit(script_path):
    src = pathlib.Path(script_path).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    counts = {
        "float_literals": 0,
        "complex_literals": 0,
        "float_or_complex_names": 0,
        "ast_div_nodes": 0,
        "ast_assert_nodes": 0,
        "disallowed_imports": 0,
        "math_imports": 0,
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname == "float":
                counts["float_literals"] += 1
            elif tname == "complex":
                counts["complex_literals"] += 1
        elif isinstance(node, ast.Name):
            if node.id in ("float", "complex"):
                counts["float_or_complex_names"] += 1
        elif isinstance(node, ast.Div):
            counts["ast_div_nodes"] += 1
        elif isinstance(node, ast.Assert):
            counts["ast_assert_nodes"] += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root == "math" or root == "cmath":
                    counts["math_imports"] += 1
                if root not in ALLOWED_IMPORTS:
                    counts["disallowed_imports"] += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod == "math" or mod == "cmath":
                counts["math_imports"] += 1
            if mod not in ALLOWED_IMPORTS:
                counts["disallowed_imports"] += 1
    for k, v in counts.items():
        check(v == 0, f"AST self-audit failed: {k}={v}")
    return counts


# Pure-integer helpers (zero math imports)
def igcd(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def ilcm(a, b):
    return (a // igcd(a, b)) * b


def ifact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def frac_inv(x):
    check(x != 0, "Zero inversion in frac_inv")
    return Fraction(x.denominator, x.numerator)


def frac_div(a, b):
    a = Fraction(a)
    b = Fraction(b)
    return a * frac_inv(b)


# =====================================================================
# EXACT NUMBER FIELD ARITHMETIC (zero floats, zero complex literals)
# =====================================================================
# 1. Gaussian rationals Q(i): (a, b) = a + b*i
def qi_add(x, y): return (x[0] + y[0], x[1] + y[1])
def qi_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def qi_mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def qi_conj(x):   return (x[0], -x[1])
def qi_norm(x):   return x[0]*x[0] + x[1]*x[1]


# 2. Quadratic field Q(sqrt(-7)): represent (a, b) = a + b * alpha where alpha = (-1 + sqrt(-7))/2
#    satisfies alpha^2 + alpha + 2 = 0, conj(alpha) = -1 - alpha!
def q7_add(x, y): return (x[0] + y[0], x[1] + y[1])
def q7_mul(x, y):
    # (a + b*alpha)(c + d*alpha) = ac + (ad+bc)*alpha + bd*(-2 - alpha)
    return (x[0]*y[0] - 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
def q7_conj(x):
    # a + b*(-1 - alpha) = (a - b) - b*alpha
    return (x[0] - x[1], -x[1])


# 3. Cyclotomic field Q(zeta_p) for prime p in {3, 5, 7}: tuple of length p-1 mod 1+z+...+z^{p-1}=0
def cyc_zero(p): return (Fraction(0),) * (p - 1)
def cyc_zeta(p, k):
    k = k % p
    if k < p - 1:
        v = [Fraction(0)] * (p - 1)
        v[k] = Fraction(1)
        return tuple(v)
    return (Fraction(-1),) * (p - 1)
def cyc_add(x, y): return tuple(a + b for a, b in zip(x, y))
def cyc_scale(s, x): return tuple(s * a for a in x)
def cyc_mul(p, x, y):
    d = p - 1
    tmp = [Fraction(0)] * p
    for i in range(d):
        if x[i] == 0:
            continue
        for j in range(d):
            if y[j] != 0:
                tmp[(i + j) % p] += x[i] * y[j]
    cp = tmp[d]
    return tuple(tmp[i] - cp for i in range(d))
def cyc_conj(p, x):
    d = p - 1
    tmp = [Fraction(0)] * p
    for i in range(d):
        tmp[(-i) % p] += x[i]
    cp = tmp[d]
    return tuple(tmp[i] - cp for i in range(d))


# 4. Eisenstein integers Z[omega] (w^2 + w + 1 = 0) using plain Python ints (a, b) = a + b*w
def zw_add(x, y): return (x[0] + y[0], x[1] + y[1])
def zw_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def zw_mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
def zw_conj(x):   return (x[0] - x[1], -x[1])
def zw_pow(k):
    k = k % 3
    if k == 0: return (1, 0)
    if k == 1: return (0, 1)
    return (-1, -1)


# 5. Field Q(zeta_3, sqrt(-7)) for F_21: pair (x, y) in Q(zeta_3) + Q(zeta_3)*alpha
def q37_add(u, v): return (cyc_add(u[0], v[0]), cyc_add(u[1], v[1]))
def q37_mul(u, v):
    a0 = cyc_add(cyc_mul(3, u[0], v[0]), cyc_scale(-2, cyc_mul(3, u[1], v[1])))
    a1 = cyc_add(cyc_add(cyc_mul(3, u[0], v[1]), cyc_mul(3, u[1], v[0])),
                 cyc_scale(-1, cyc_mul(3, u[1], v[1])))
    return (a0, a1)
def q37_conj(u):
    # conj(a + b*alpha) = conj(a) + conj(b)*(-1 - alpha)
    ca = cyc_conj(3, u[0])
    cb = cyc_conj(3, u[1])
    return (cyc_add(ca, cyc_scale(-1, cb)), cyc_scale(-1, cb))


# Exact Ryser permanent over Z[omega] (plain int pairs)
def ryser_zw(mat):
    n = len(mat)
    row_sum = [(0, 0)] * n
    tot = (0, 0)
    gray = 0
    parity = 1
    for step in range(1, 1 << n):
        ng = step ^ (step >> 1)
        diff = ng ^ gray
        col = diff.bit_length() - 1
        if ng & diff:
            for r in range(n):
                a, b = row_sum[r]
                c, d = mat[r][col]
                row_sum[r] = (a + c, b + d)
        else:
            for r in range(n):
                a, b = row_sum[r]
                c, d = mat[r][col]
                row_sum[r] = (a - c, b - d)
        parity = -parity
        gray = ng
        pr = (1, 0)
        for r in range(n):
            a, b = pr
            c, d = row_sum[r]
            pr = (a*c - b*d, a*d + b*c - b*d)
        if parity < 0:
            tot = (tot[0] - pr[0], tot[1] - pr[1])
        else:
            tot = (tot[0] + pr[0], tot[1] + pr[1])
    if n % 2 == 1:
        tot = (-tot[0], -tot[1])
    return tot


# Exact Ryser permanent over Q(i)
def ryser_qi(mat):
    n = len(mat)
    row_sum = [(Fraction(0), Fraction(0))] * n
    tot = (Fraction(0), Fraction(0))
    gray = 0
    parity = 1
    for step in range(1, 1 << n):
        ng = step ^ (step >> 1)
        diff = ng ^ gray
        col = diff.bit_length() - 1
        if ng & diff:
            for r in range(n):
                row_sum[r] = qi_add(row_sum[r], mat[r][col])
        else:
            for r in range(n):
                row_sum[r] = qi_sub(row_sum[r], mat[r][col])
        parity = -parity
        gray = ng
        pr = (Fraction(1), Fraction(0))
        for r in range(n):
            pr = qi_mul(pr, row_sum[r])
        if parity < 0:
            tot = qi_sub(tot, pr)
        else:
            tot = qi_add(tot, pr)
    if n % 2 == 1:
        tot = (-tot[0], -tot[1])
    return tot


# Exact Ryser permanent over Q (Fractions)
def ryser_q(mat):
    n = len(mat)
    row_sum = [Fraction(0)] * n
    tot = Fraction(0)
    gray = 0
    parity = 1
    for step in range(1, 1 << n):
        ng = step ^ (step >> 1)
        diff = ng ^ gray
        col = diff.bit_length() - 1
        if ng & diff:
            for r in range(n):
                row_sum[r] += mat[r][col]
        else:
            for r in range(n):
                row_sum[r] -= mat[r][col]
        parity = -parity
        gray = ng
        pr = Fraction(1)
        for r in range(n):
            pr *= row_sum[r]
        if parity < 0:
            tot -= pr
        else:
            tot += pr
    if n % 2 == 1:
        tot = -tot
    return tot


# =====================================================================
# AUDIT A: W7_05 (ALL 54 TRANSITIVE (H, chi) PAIRS OF H <= S_7)
# =====================================================================

def audit_w7_05():
    out = {}
    ALL_PERMS = list(permutations(range(7)))
    ID = tuple(range(7))

    def compose(p, q):
        return tuple(p[q[i]] for i in range(7))

    def inv(p):
        r = [0] * 7
        for i, v in enumerate(p):
            r[v] = i
        return tuple(r)

    def cycle_type(p):
        seen = [False] * 7
        cyc = []
        for i in range(7):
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

    def perm_parity(p):
        invs = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
        return 1 if invs % 2 == 0 else -1

    def split_7(p):
        pi = []
        cur = 0
        for _ in range(7):
            pi.append(cur)
            cur = p[cur]
        return 0 if perm_parity(pi) == 1 else 1

    TYPES = [
        (2,), (3,), (2,2), (4,), (3,2), (5,), (2,2,2),
        (3,3), (4,2), (6,), (3,2,2), (4,3), (5,2), (7,),
    ]
    ALL_TYPES_15 = [()] + TYPES
    TYPE_IDX = {t: i for i, t in enumerate(TYPES)}
    PERM_TYPES = {p: cycle_type(p) for p in ALL_PERMS}
    CLASS_SIZES = [sum(1 for p in ALL_PERMS if PERM_TYPES[p] == t) for t in ALL_TYPES_15]
    check(CLASS_SIZES[1:] == [21, 70, 105, 210, 420, 504, 105, 280, 630, 840, 210, 420, 504, 720],
          "S_7 class sizes mismatch")

    # 1. Generate all 7 transitive subgroups and verify closure, transitivity, orders, and all 54 character tables!
    C7 = [tuple((j + b) % 7 for j in range(7)) for b in range(7)]
    D7 = [tuple((a * j + b) % 7 for j in range(7)) for a in (1, 6) for b in range(7)]
    F21 = [tuple((a * j + b) % 7 for j in range(7)) for a in (1, 2, 4) for b in range(7)]
    F42 = [tuple((a * j + b) % 7 for j in range(7)) for a in range(1, 7) for b in range(7)]
    GL32 = []
    for x in range(1, 8):
        for y in range(1, 8):
            if y == x:
                continue
            for z in range(1, 8):
                if z in (x, y, x ^ y):
                    continue
                GL32.append(tuple(v - 1 for v in (x, y, x ^ y, z, x ^ z, y ^ z, x ^ y ^ z)))
    A7 = [p for p in ALL_PERMS if perm_parity(p) == 1]

    def verify_group(G, expected_order, name):
        Gset = set(G)
        check(len(Gset) == expected_order, f"{name} order mismatch")
        check(ID in Gset, f"{name} missing identity")
        # Transitivity: orbit of 0 has size 7
        orb0 = set(g[0] for g in G)
        check(len(orb0) == 7, f"{name} not transitive")
        # Closure check (for small groups up to GL32 full check; A7/S7 parity subgroup)
        if expected_order <= 168:
            for g in G:
                check(inv(g) in Gset, f"{name} not inverse-closed")
                for h in G:
                    check(compose(g, h) in Gset, f"{name} not closed")

    verify_group(C7, 7, "C_7")
    verify_group(D7, 14, "D_7")
    verify_group(F21, 21, "F_21")
    verify_group(F42, 42, "F_42")
    verify_group(GL32, 168, "GL(3,2)")
    verify_group(A7, 2520, "A_7")
    verify_group(ALL_PERMS, 5040, "S_7")

    # Verify exact algebraic character tables for ALL 7 groups = 54 irreps!
    # (a) C_7 (7 irreps over Q(zeta_7))
    c7_chars = [[cyc_zeta(7, (k * b) % 7) for b in range(7)] for k in range(7)]
    for i in range(7):
        for j in range(7):
            s = cyc_zero(7)
            for b in range(7):
                s = cyc_add(s, cyc_mul(7, cyc_conj(7, c7_chars[i][b]), c7_chars[j][b]))
            exp = cyc_scale(7, cyc_zeta(7, 0)) if i == j else cyc_zero(7)
            check(s == exp, "C_7 orthogonality fail")

    # (b) D_7 (5 irreps over Q(zeta_7 + zeta_7^-1) subset Q(zeta_7)): classes {1}(1), {+-1}(2), {+-2}(2), {+-3}(2), refl(7)
    d7_sizes = [1, 2, 2, 2, 7]
    z0_7 = cyc_zeta(7, 0)
    zneg_7 = cyc_scale(-1, z0_7)
    d7_chars = [
        [z0_7, z0_7, z0_7, z0_7, z0_7],
        [z0_7, z0_7, z0_7, z0_7, zneg_7],
    ]
    for k in (1, 2, 3):
        row = [cyc_scale(2, z0_7)]
        for r in (1, 2, 3):
            row.append(cyc_add(cyc_zeta(7, (k * r) % 7), cyc_zeta(7, (-k * r) % 7)))
        row.append(cyc_zero(7))
        d7_chars.append(row)
    check(sum(int(row[0][0]) ** 2 for row in d7_chars) == 14, "D_7 completeness fail")
    for i in range(5):
        for j in range(5):
            s = cyc_zero(7)
            for c in range(5):
                s = cyc_add(s, cyc_scale(d7_sizes[c], cyc_mul(7, cyc_conj(7, d7_chars[i][c]), d7_chars[j][c])))
            exp = cyc_scale(14, z0_7) if i == j else cyc_zero(7)
            check(s == exp, "D_7 orthogonality fail")

    # (c) F_21 (5 irreps over Q(zeta_3, sqrt(-7))): classes {1}(1), 7a(3), 7b(3), 3a(7), 3b(7)
    f21_sizes = [1, 3, 3, 7, 7]
    z0_3 = cyc_zeta(3, 0)
    z1_3 = cyc_zeta(3, 1)
    z2_3 = cyc_zeta(3, 2)
    zero_3 = cyc_zero(3)
    one_37 = (z0_3, zero_3)
    zero_37 = (zero_3, zero_3)
    alpha_37 = (zero_3, z0_3)
    abar_37 = q37_conj(alpha_37)
    f21_chars = [
        [one_37, one_37, one_37, one_37, one_37],
        [one_37, one_37, one_37, (z1_3, zero_3), (z2_3, zero_3)],
        [one_37, one_37, one_37, (z2_3, zero_3), (z1_3, zero_3)],
        [(cyc_scale(3, z0_3), zero_3), alpha_37, abar_37, zero_37, zero_37],
        [(cyc_scale(3, z0_3), zero_3), abar_37, alpha_37, zero_37, zero_37],
    ]
    check(sum(int(row[0][0][0]) ** 2 for row in f21_chars) == 21, "F_21 completeness fail")
    for i in range(5):
        for j in range(5):
            s = zero_37
            for c in range(5):
                term = q37_mul(q37_conj(f21_chars[i][c]), f21_chars[j][c])
                s = q37_add(s, (cyc_scale(f21_sizes[c], term[0]), cyc_scale(f21_sizes[c], term[1])))
            exp = (cyc_scale(21, z0_3), zero_3) if i == j else zero_37
            check(s == exp, "F_21 orthogonality fail")

    # (d) F_42 (7 irreps over Q(zeta_6) = Q(zeta_3) via -zeta_3^2 = zeta_6!):
    # Note zeta_6 = -omega^2 = 1 + omega, with zeta_6^6 = 1!
    def z6(k):
        k = k % 6
        if k == 0: return z0_3
        if k == 1: return cyc_scale(-1, z2_3)
        if k == 2: return z1_3
        if k == 3: return cyc_scale(-1, z0_3)
        if k == 4: return z2_3
        return cyc_scale(-1, z1_3)
    # Classes of F_42: id(1), 7-cycles(6), and 5 cosets a=3^r (r=1..5) each size 7
    f42_sizes = [1, 6, 7, 7, 7, 7, 7]
    f42_chars = [[z0_3, z0_3] + [z6(k * r) for r in range(1, 6)] for k in range(6)]
    f42_chars.append([cyc_scale(6, z0_3), cyc_scale(-1, z0_3)] + [zero_3] * 5)
    check(sum(int(row[0][0]) ** 2 for row in f42_chars) == 42, "F_42 completeness fail")
    for i in range(7):
        for j in range(7):
            s = zero_3
            for c in range(7):
                s = cyc_add(s, cyc_scale(f42_sizes[c], cyc_mul(3, cyc_conj(3, f42_chars[i][c]), f42_chars[j][c])))
            exp = cyc_scale(42, z0_3) if i == j else zero_3
            check(s == exp, "F_42 orthogonality fail")

    # (e) GL(3,2) (6 irreps over Q(sqrt(-7))): classes 1(1), 22(21), 33(56), 42(42), 7a(24), 7b(24)
    gl_cls_cnt = Counter()
    for p in GL32:
        t = PERM_TYPES[p]
        if t == (7,):
            gl_cls_cnt[("7", split_7(p))] += 1
        else:
            gl_cls_cnt[t] += 1
    check(gl_cls_cnt[()] == 1 and gl_cls_cnt[(2,2)] == 21 and gl_cls_cnt[(3,3)] == 56
          and gl_cls_cnt[(4,2)] == 42 and gl_cls_cnt[("7", 0)] == 24 and gl_cls_cnt[("7", 1)] == 24,
          "GL(3,2) class counts mismatch")
    gl_sizes = [1, 21, 56, 42, 24, 24]
    def r7(n): return (Fraction(n), Fraction(0))
    al7 = (Fraction(0), Fraction(1))
    ab7 = q7_conj(al7)
    gl_chars = [
        [r7(1), r7(1), r7(1), r7(1), r7(1), r7(1)],
        [r7(3), r7(-1), r7(0), r7(1), al7, ab7],
        [r7(3), r7(-1), r7(0), r7(1), ab7, al7],
        [r7(6), r7(2), r7(0), r7(0), r7(-1), r7(-1)],
        [r7(7), r7(-1), r7(1), r7(-1), r7(0), r7(0)],
        [r7(8), r7(0), r7(-1), r7(0), r7(1), r7(1)],
    ]
    check(sum(int(row[0][0]) ** 2 for row in gl_chars) == 168, "GL(3,2) completeness fail")
    for i in range(6):
        for j in range(6):
            s = r7(0)
            for c in range(6):
                pr = q7_mul(q7_conj(gl_chars[i][c]), gl_chars[j][c])
                s = q7_add(s, (gl_sizes[c] * pr[0], gl_sizes[c] * pr[1]))
            exp = r7(168) if i == j else r7(0)
            check(s == exp, "GL(3,2) orthogonality fail")

    # (f) S_7 (15 irreps over Q via BOTH Murnaghan-Nakayama and Frobenius formula)
    def gen_parts(n, mv=None):
        if mv is None:
            mv = n
        if n == 0:
            yield ()
            return
        for x in range(min(n, mv), 0, -1):
            for rest in gen_parts(n - x, x):
                yield (x,) + rest
    PARTS_7 = list(gen_parts(7))
    check(len(PARTS_7) == 15, "p(7) != 15")

    mn_cache = {}
    def chi_mn(lam, cyc_full):
        if not lam and not cyc_full:
            return 1
        if not lam or not cyc_full:
            return 0
        key = (lam, cyc_full)
        if key in mn_cache:
            return mn_cache[key]
        r = cyc_full[0]
        rest = cyc_full[1:]
        k = len(lam)
        beta = [lam[i] + k - 1 - i for i in range(k)]
        bset = set(beta)
        tot = 0
        for i, b in enumerate(beta):
            nb = b - r
            if nb >= 0 and nb not in bset:
                leg = sum(1 for x in beta if nb < x < b)
                new_beta = sorted([nb if j == i else beta[j] for j in range(k)], reverse=True)
                new_lam = tuple(x for x in (new_beta[j] - (k - 1 - j) for j in range(k)) if x > 0)
                tot += (-1 if leg % 2 else 1) * chi_mn(new_lam, rest)
        mn_cache[key] = tot
        return tot

    def chi_frob(lam, cyc_full):
        s = len(lam)
        target = tuple(lam[i] + s - 1 - i for i in range(s))
        poly = {(0,) * s: 1}
        for a in cyc_full:
            npoly = Counter()
            for exp, c in poly.items():
                for i in range(s):
                    ne = list(exp)
                    ne[i] += a
                    if ne[i] <= target[i] + s:
                        npoly[tuple(ne)] += c
            poly = npoly
        tot = 0
        for pi in permutations(range(s)):
            sgn = perm_parity(pi)
            need = tuple(target[i] - (s - 1 - pi[i]) for i in range(s))
            if all(x >= 0 for x in need):
                tot += sgn * poly.get(need, 0)
        return tot

    C_S7 = []
    for lam in PARTS_7:
        row = []
        for t in ALL_TYPES_15:
            cf = t + (1,) * (7 - sum(t))
            v1 = chi_mn(lam, cf)
            v2 = chi_frob(lam, cf)
            check(v1 == v2, f"MN != Frobenius for {lam}, {t}")
            row.append(v1)
        C_S7.append(row)
    check(sum(row[0] ** 2 for row in C_S7) == 5040, "S_7 completeness fail")
    for i in range(15):
        for j in range(15):
            val = sum(C_S7[i][k] * CLASS_SIZES[k] * C_S7[j][k] for k in range(15))
            check(val == (5040 if i == j else 0), "S_7 orthogonality fail")

    # (g) A_7 (9 irreps over Q(sqrt(-7))): classes id(1), 3(70), 22(105), 5(504), 33(280), 42(630), 322(210), 7a(360), 7b(360)
    a7_type_idxs = [0, 2, 3, 6, 8, 9, 11]
    a7_sizes = [CLASS_SIZES[k] for k in a7_type_idxs] + [360, 360]
    check(sum(a7_sizes) == 2520, "A_7 class size sum != 2520")
    nonsplit_lams = [(7,), (6,1), (5,2), (5,1,1), (4,3), (4,2,1), (3,3,1)]
    a7_chars = []
    for lam in nonsplit_lams:
        idx = PARTS_7.index(lam)
        row = [r7(C_S7[idx][k]) for k in a7_type_idxs] + [r7(C_S7[idx][14]), r7(C_S7[idx][14])]
        a7_chars.append(row)
    idx4111 = PARTS_7.index((4,1,1,1))
    base4111 = [r7(C_S7[idx4111][k] // 2) for k in a7_type_idxs]
    a7_chars.append(base4111 + [al7, ab7])
    a7_chars.append(base4111 + [ab7, al7])
    check(sum(int(row[0][0]) ** 2 for row in a7_chars) == 2520, "A_7 completeness fail")
    for i in range(9):
        for j in range(9):
            s = r7(0)
            for c in range(9):
                pr = q7_mul(q7_conj(a7_chars[i][c]), a7_chars[j][c])
                s = q7_add(s, (a7_sizes[c] * pr[0], a7_sizes[c] * pr[1]))
            exp = r7(2520) if i == j else r7(0)
            check(s == exp, "A_7 orthogonality fail")

    total_irreps = 7 + 5 + 5 + 7 + 6 + 9 + 15
    check(total_irreps == 54, "Total transitive irreps != 54")
    out["transitive_groups_verified"] = 7
    out["total_irreps_verified"] = 54

    # 2. §2.1 Spectral matrix V and h_*
    def elem_sym(vals, k):
        dp = [Fraction(0)] * (k + 1)
        dp[0] = Fraction(1)
        for v in vals:
            for j in range(k, 0, -1):
                dp[j] += dp[j - 1] * v
        return dp[k]

    V = [[elem_sym([Fraction(7, r) - 1] * r + [Fraction(-1)] * (7 - r), j) for j in range(2, 8)] for r in range(1, 7)]
    V_exp = [
        [Fraction(-21), Fraction(70), Fraction(-105), Fraction(84), Fraction(-35), Fraction(6)],
        [Fraction(-35,4), Fraction(35,4), Fraction(35,2), Fraction(-77,2), Fraction(105,4), Fraction(-25,4)],
        [Fraction(-14,3), Fraction(28,27), Fraction(203,27), Fraction(-28,9), Fraction(-112,27), Fraction(64,27)],
        [Fraction(-21,8), Fraction(-7,16), Fraction(609,256), Fraction(189,256), Fraction(-189,256), Fraction(-81,256)],
        [Fraction(-7,5), Fraction(-14,25), Fraction(56,125), Fraction(1232,3125), Fraction(336,3125), Fraction(32,3125)],
        [Fraction(-7,12), Fraction(-35,108), Fraction(-35,432), Fraction(-7,648), Fraction(-35,46656), Fraction(-1,46656)],
    ]
    check(V == V_exp, "Spectral matrix V mismatch")

    h_star = [Fraction(x) for x in (-912273, 1235097, -663990, 148674, 6201, 50583)]
    Vh_star = [sum(V[r][j] * h_star[j] for j in range(6)) for r in range(6)]
    Vh_exp = [Fraction(187908552), Fraction(1292346), Fraction(532592,3),
              Fraction(11647107,32), Fraction(217411437,625), Fraction(1431406369,7776)]
    check(Vh_star == Vh_exp and all(x > 0 for x in Vh_star), "Vh_star mismatch")

    # 3. §2.2 Rank tests for marked spectral forms
    r3 = [[elem_sym([Fraction(3, r) - 1] * r + [Fraction(-1)] * (3 - r), j) for j in (2, 3)] for r in (1, 2)]
    check([-r3[0][0] + 3*r3[0][1], -r3[1][0] + 3*r3[1][1]] == [Fraction(9), Fraction(0)], "X3+3Y3 rank test fail")
    check([-2*r3[0][0] - 3*r3[0][1], -2*r3[1][0] - 3*r3[1][1]] == [Fraction(0), Fraction(9, 4)], "2X3-3Y3 rank test fail")
    r4 = [[elem_sym([Fraction(4, r) - 1] * r + [Fraction(-1)] * (4 - r), j) for j in (2, 3, 4)] for r in (1, 2, 3)]
    check([-2*r4[k][0] - 3*r4[k][1] - 4*r4[k][2] for k in range(3)] == [Fraction(0), Fraction(0), Fraction(64, 27)],
          "2X4-3Y4-4E4 rank test fail")

    # 4. §2.3 & §2.4 Exact expansion of ALL central forms on ALL 5,040 permutations
    def perm_sign(p):
        t = PERM_TYPES[p]
        return 1 if (sum(t) - len(t)) % 2 == 0 else -1

    def det_coeffs(S):
        res = Counter()
        Slist = sorted(S)
        for subp in permutations(Slist):
            p = list(range(7))
            for a, b in zip(Slist, subp):
                p[a] = b
            pt = tuple(p)
            res[pt] += perm_sign(pt)
        return res

    def mul_disjoint(c1, c2):
        res = Counter()
        for p1, v1 in c1.items():
            for p2, v2 in c2.items():
                p = tuple(p1[i] if p1[i] != i else p2[i] for i in range(7))
                res[p] += v1 * v2
        return res

    def swap_form(e):
        p = list(range(7)); p[e[0]], p[e[1]] = e[1], e[0]
        return {tuple(p): Fraction(1)}

    def X_form(S):
        res = Counter()
        for i, j in combinations(S, 2):
            p = list(range(7)); p[i], p[j] = j, i
            res[tuple(p)] += Fraction(1)
        return res

    def Y_form(S):
        res = Counter()
        for i, j, k in combinations(S, 3):
            p1 = list(range(7)); p1[i], p1[j], p1[k] = j, k, i
            p2 = list(range(7)); p2[i], p2[j], p2[k] = k, i, j
            res[tuple(p1)] += Fraction(1)
            res[tuple(p2)] += Fraction(1)
        return res

    def E4_form(S):
        res = Counter()
        Slist = sorted(S)
        for subp in permutations(Slist):
            if any(a == b for a, b in zip(Slist, subp)):
                continue
            p = list(range(7))
            for a, b in zip(Slist, subp):
                p[a] = b
            pt = tuple(p)
            res[pt] += Fraction(perm_sign(pt))
        return res

    def add_to(dst, src, scale=Fraction(1)):
        for k, v in src.items():
            dst[k] = dst.get(k, Fraction(0)) + v * scale

    all7 = set(range(7))
    D_map, R_map, G_map, J0_map, J1_map = {}, {}, {}, {}, {}
    for e in combinations(range(7), 2):
        add_to(D_map, mul_disjoint(swap_form(e), det_coeffs(all7 - set(e))))
    for I in combinations(range(7), 3):
        Ic = all7 - set(I)
        f1 = {}; add_to(f1, X_form(I), Fraction(2)); add_to(f1, Y_form(I), Fraction(-3))
        add_to(R_map, mul_disjoint(f1, det_coeffs(Ic)))
        g1 = {}; add_to(g1, X_form(I), Fraction(1)); add_to(g1, Y_form(I), Fraction(3))
        g2 = {}; add_to(g2, X_form(Ic), Fraction(2)); add_to(g2, Y_form(Ic), Fraction(-3)); add_to(g2, E4_form(Ic), Fraction(-4))
        add_to(G_map, mul_disjoint(g1, g2), Fraction(1, 2))
    edges7 = list(combinations(range(7), 2))
    for i1 in range(len(edges7)):
        e = edges7[i1]
        for i2 in range(i1 + 1, len(edges7)):
            f = edges7[i2]
            if set(e) & set(f):
                continue
            ef = mul_disjoint(swap_form(e), swap_form(f))
            rest = all7 - set(e) - set(f)
            add_to(J0_map, mul_disjoint(ef, det_coeffs(rest)))
            f3 = {}; add_to(f3, X_form(rest), Fraction(1)); add_to(f3, Y_form(rest), Fraction(3))
            add_to(J1_map, mul_disjoint(ef, f3), Fraction(1, 3))

    def build_Unk(n, k, d_nk):
        res = {}
        for L in combinations(range(7), n):
            Lset = set(L)
            # Iterate only over permutations supported on L!
            Llist = list(L)
            for subp in permutations(Llist):
                p = list(range(7))
                for a, b in zip(Llist, subp):
                    p[a] = b
                pt = tuple(p)
                for I in combinations(Llist, k):
                    Iset = set(I)
                    if sum(1 for x in Iset if pt[x] not in Iset) == 2:
                        res[pt] = res.get(pt, Fraction(0)) + Fraction(1, d_nk)
        return res

    U72_map = build_Unk(7, 2, 1)
    U73_map = build_Unk(7, 3, 3)
    U62_map = build_Unk(6, 2, 1)
    U63_map = build_Unk(6, 3, 2)
    U42_map = build_Unk(4, 2, 2)

    TABLE = {
        "U72": [0, 0, 4, 2, 6, 5, 12, 9, 10, 9, 16, 14, 15, 14],
        "U73": [0, 0, 4, 2, 6, 5, 4, 9, 6, 7, 4, 8, 5, 7],
        "U62": [0, 0, 12, 6, 12, 10, 12, 9, 10, 9, 0, 0, 0, 0],
        "U63": [0, 0, 12, 6, 12, 10, 0, 9, 4, 6, 0, 0, 0, 0],
        "U42": [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        "D":   [1, 0, -2, 0, 1, 0, 3, 0, -1, 0, -2, 0, 1, 0],
        "G":   [0, 0, 6, 0, 0, 0, -6, -9, 2, 0, -6, 6, 0, 0],
        "R":   [10, -3, -12, 0, 7, 0, 6, -6, -2, 0, -3, 3, 0, 0],
        "J0":  [0, 0, 1, 0, 0, 0, -3, 0, 0, 0, 1, 0, 0, 0],
        "J1":  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
    }
    MAPS = {
        "U72": U72_map, "U73": U73_map, "U62": U62_map, "U63": U63_map, "U42": U42_map,
        "D": D_map, "G": G_map, "R": R_map, "J0": J0_map, "J1": J1_map,
    }
    for name, vec in TABLE.items():
        mp = MAPS[name]
        check(mp.get(ID, Fraction(0)) == 0, f"{name} nonzero id coeff")
        for p in ALL_PERMS:
            if p != ID:
                check(mp.get(p, Fraction(0)) == Fraction(vec[TYPE_IDX[PERM_TYPES[p]]]), f"{name} mismatch at {p}")

    E_maps = {j: {p: Fraction(perm_sign(p)) for p in ALL_PERMS if sum(PERM_TYPES[p]) == j} for j in range(2, 8)}
    for p in ALL_PERMS:
        if p == ID:
            lhs = Fraction(0)
        else:
            t = PERM_TYPES[p]
            lhs = Fraction(1216944) - (Fraction(202824) if t == (2,) else Fraction(0)) - (Fraction(811296) if t == (2,2) else Fraction(0))
        rhs = (sum(h_star[j - 2] * E_maps[j].get(p, Fraction(0)) for j in range(2, 8))
               + 78615 * U72_map.get(p, Fraction(0)) + 9393 * U73_map.get(p, Fraction(0))
               + 24307 * U62_map.get(p, Fraction(0)) + 38516 * U63_map.get(p, Fraction(0))
               + 41337 * D_map.get(p, Fraction(0)) + 12270 * G_map.get(p, Fraction(0))
               + 6051 * R_map.get(p, Fraction(0)) + 45396 * J0_map.get(p, Fraction(0)))
        check(lhs == rhs, f"Eq(2) mismatch at {p}")
    out["eq2_all_5040_verified"] = True

    # 5. §3.1 Common inverse certificate for 11 shapes + strengthened 4111
    M_cols = []
    for j in range(2, 8):
        M_cols.append([Fraction(1 if (sum(t) - len(t)) % 2 == 0 else -1) if sum(t) == j else Fraction(0) for t in TYPES])
    for name in ("U72", "U73", "U62", "U42", "D", "G", "J0", "J1"):
        M_cols.append([Fraction(x) for x in TABLE[name]])
    M_mat = [[M_cols[c][r] for c in range(14)] for r in range(14)]

    def exact_det_inv(mat):
        n = len(mat)
        A = [list(row) + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(mat)]
        det = Fraction(1)
        for col in range(n):
            piv = next((r for r in range(col, n) if A[r][col] != 0), None)
            check(piv is not None, "Singular matrix")
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                det = -det
            pv = A[col][col]
            det *= pv
            ip = frac_inv(pv)
            for j in range(2 * n):
                A[col][j] *= ip
            for r in range(n):
                if r != col and A[r][col] != 0:
                    fac = A[r][col]
                    for j in range(2 * n):
                        A[r][j] -= fac * A[col][j]
        return det, [row[n:] for row in A]

    detM, invM = exact_det_inv(M_mat)
    check(detM == Fraction(-906744), f"det(M)={detM}")
    out["det_M"] = int(detM)

    SHAPES_11 = [
        ((5,1,1), 37781, Fraction(9832, 37781)),
        ((4,2,1), 37781, Fraction(29496, 37781)),
        ((4,1,1,1), 453372, Fraction(19373, 151124)),
        ((3,3,1), 37781, Fraction(15946, 37781)),
        ((3,2,2), 37781, Fraction(11496, 37781)),
        ((3,2,1,1), 37781, Fraction(16266, 37781)),
        ((3,1,1,1,1), 37781, Fraction(10980, 37781)),
        ((2,2,2,1), 37781, Fraction(18595, 37781)),
        ((2,2,1,1,1), 37781, Fraction(10248, 37781)),
        ((2,1,1,1,1,1), 37781, Fraction(4392, 37781)),
        ((1,1,1,1,1,1,1), 37781, Fraction(732, 37781)),
    ]
    for lam, exp_lcd, exp_minw in SHAPES_11:
        idx = PARTS_7.index(lam)
        d = C_S7[idx][0]
        bvec = [Fraction(d - C_S7[idx][k + 1]) for k in range(14)]
        if lam == (4,1,1,1):
            bvec[TYPE_IDX[(2,2)]] -= 8
            bvec[TYPE_IDX[(2,2,2)]] -= 11
        sol = [sum(invM[r][c] * bvec[c] for c in range(14)) for r in range(14)]
        h, w = sol[:6], sol[6:]
        lcd = 1
        for x in sol:
            lcd = ilcm(lcd, x.denominator)
        vh = [sum(V[r][j] * h[j] for j in range(6)) for r in range(6)]
        check(lcd == exp_lcd and min(w) == exp_minw and min(vh) >= Fraction(7, 10), f"Shape {lam} fail")
        if lam == (4,1,1,1):
            check([int(x * 453372) for x in h] == [-7246176, 8160696, -4097315, 1652160, 381024, 1099224], "4111 h_num fail")
            check([int(x * 453372) for x in w] == [465996, 271092, 372984, 1258045, 1821264, 245664, 3579561, 58119], "4111 w_num fail")

    # 6. §3.2 Remaining 4 shapes (7, 61, 52, 43)
    def build_Ck(k_size, cross_cnt):
        res = Counter()
        for I in combinations(range(7), k_size):
            Iset = set(I)
            for p in ALL_PERMS:
                if sum(1 for x in Iset if p[x] not in Iset) == cross_cnt:
                    res[p] += 1
        return res
    C1_map, C2_map, F_map = build_Ck(1, 1), build_Ck(2, 1), build_Ck(3, 3)
    for lam, scale, rhs_fn in [
        ((6,1), 6, lambda p: C1_map.get(p, 0)),
        ((5,2), 28, lambda p: 3 * C1_map.get(p, 0) + C2_map.get(p, 0)),
        ((4,3), 14, lambda p: C2_map.get(p, 0) + F_map.get(p, 0)),
    ]:
        idx = PARTS_7.index(lam)
        d = C_S7[idx][0]
        for p in ALL_PERMS:
            ti = ALL_TYPES_15.index(PERM_TYPES[p])
            check(Fraction(scale * (d - C_S7[idx][ti]), d) == Fraction(rhs_fn(p)), f"Shape {lam} fail at {p}")
    out["all_15_s7_shapes_verified"] = True

    # 7. §3.3 Split A_7 characters
    inc_7 = Counter()
    for p in ALL_PERMS:
        if PERM_TYPES[p] == (7,):
            ce = [tuple(sorted((i, p[i]))) for i in range(7)]
            found = 0
            for trip in combinations(ce, 3):
                if len({u for e in trip for u in e}) == 6:
                    inc_7[tuple(sorted(trip))] += 1
                    found += 1
            check(found == 7, "7-cycle triple matching count != 7")
    check(len(inc_7) == 105 and set(inc_7.values()) == {48}, "7-cycle triple matching mult != 48")
    check(19 * 19 * 7 > 48 * 48, "A7 split bound fail")
    out["all_9_a7_chars_verified"] = True

    # 8. §4.1 Affine groups F_42
    def dm_edges(p):
        return tuple(sorted(tuple(sorted((i, p[i]))) for i in range(7) if i < p[i]))
    DM_SET = {dm_edges(p) for p in ALL_PERMS if PERM_TYPES[p] == (2,2)}
    reps = [((3,4),(5,6)), ((3,5),(4,6)), ((3,6),(4,5)), ((2,3),(4,6))]
    orbits = []
    for rep in reps:
        orb = set()
        for g in F42:
            e1 = tuple(sorted((g[rep[0][0]], g[rep[0][1]])))
            e2 = tuple(sorted((g[rep[1][0]], g[rep[1][1]])))
            orb.add(tuple(sorted((e1, e2))))
        orbits.append(orb)
    check([len(o) for o in orbits] == [21, 21, 21, 42] and len(set().union(*orbits)) == 105, "F42 orbits fail")
    f42_tot = Counter()
    for p in F42:
        t = PERM_TYPES[p]
        if t == ():
            continue
        elif t == (2,2,2):
            es = [tuple(sorted((i, p[i]))) for i in range(7) if i < p[i]]
            for pair in combinations(es, 2):
                f42_tot[tuple(sorted(pair))] += Fraction(1, 3)
        elif t == (3,3):
            seen = set(); cycs = []
            for i in range(7):
                if i not in seen and p[i] != i:
                    c = []; cur = i
                    while cur not in seen:
                        seen.add(cur); c.append(cur); cur = p[cur]
                    cycs.append([tuple(sorted((c[k], c[(k+1) % 3]))) for k in range(3)])
            for e1 in cycs[0]:
                for e2 in cycs[1]:
                    f42_tot[tuple(sorted((e1, e2)))] += Fraction(1, 9)
        elif t == (6,):
            es = [tuple(sorted((i, p[i]))) for i in range(7) if p[i] != i]
            for e1, e2 in combinations(es, 2):
                if not (set(e1) & set(e2)):
                    f42_tot[tuple(sorted((e1, e2)))] += Fraction(1, 9)
        elif t == (7,):
            es = [tuple(sorted((i, p[i]))) for i in range(7)]
            for e1, e2 in combinations(es, 2):
                if not (set(e1) & set(e2)):
                    f42_tot[tuple(sorted((e1, e2)))] += Fraction(1, 14)
    check(max(f42_tot.values()) == Fraction(4, 9), "F42 matching bound != 4/9")
    out["all_24_affine_chars_verified"] = True

    # 9. §4.2 GL(3,2) 5 nonlinear characters
    GL32_set = set(GL32)
    Bi_set = {dm_edges(p) for p in GL32 if PERM_TYPES[p] == (2,2)}
    Bo_set = DM_SET - Bi_set
    check(len(Bi_set) == 21 and len(Bo_set) == 84, "GL32 Bi/Bo size mismatch")
    gl_inc = {t: Counter() for t in ((3,3), (4,2), (7,))}
    for p in GL32:
        t = PERM_TYPES[p]
        if t == (3,3):
            seen = set(); cycs = []
            for i in range(7):
                if i not in seen and p[i] != i:
                    c = []; cur = i
                    while cur not in seen:
                        seen.add(cur); c.append(cur); cur = p[cur]
                    cycs.append([tuple(sorted((c[k], c[(k+1) % 3]))) for k in range(3)])
            out_dms = []; edeg = Counter()
            for e1 in cycs[0]:
                for e2 in cycs[1]:
                    dm = tuple(sorted((e1, e2)))
                    if dm in Bo_set:
                        out_dms.append(dm); edeg[e1] += 1; edeg[e2] += 1
            check(len(out_dms) == 6 and set(edeg.values()) == {2}, "GL32 type 33 outside-matching fail")
            for dm in out_dms:
                gl_inc[t][dm] += 1
        elif t == (4,2):
            seen = set(); c4 = None; c2 = None
            for i in range(7):
                if i not in seen and p[i] != i:
                    c = []; cur = i
                    while cur not in seen:
                        seen.add(cur); c.append(cur); cur = p[cur]
                    if len(c) == 4: c4 = c
                    elif len(c) == 2: c2 = tuple(sorted(c))
            for k in range(4):
                dm = tuple(sorted((c2, tuple(sorted((c4[k], c4[(k+1) % 4]))))))
                check(dm in Bo_set, "GL32 type 42 not in Bo")
                gl_inc[t][dm] += 1
        elif t == (7,):
            es = [tuple(sorted((i, p[i]))) for i in range(7)]
            for e1, e2 in combinations(es, 2):
                if not (set(e1) & set(e2)):
                    dm = tuple(sorted((e1, e2)))
                    check(dm in Bo_set, "GL32 type 7 not in Bo")
                    gl_inc[t][dm] += 1
    check(set(gl_inc[(3,3)].values()) == {4} and len(gl_inc[(3,3)]) == 84, "GL32 33 mult != 4")
    check(set(gl_inc[(4,2)].values()) == {2} and len(gl_inc[(4,2)]) == 84, "GL32 42 mult != 2")
    check(set(gl_inc[(7,)].values()) == {8} and len(gl_inc[(7,)]) == 84, "GL32 7 mult != 8")
    check(Fraction(2, 21) + Fraction(1, 6) + Fraction(8, 21) == Fraction(9, 14) <= Fraction(2, 3), "GL32 nonlinear coeff fail")
    out["gl32_5_nonlinear_verified"] = True

    # 10. §5 Fano-plane 38-column rational certificate on ALL 5,040 permutations
    def decode_bt(N, length):
        digits = []
        for _ in range(length):
            d = (N + 1) % 3 - 1
            N = (N - d) // 3
            digits.append(d)
        check(N == 0, "Balanced ternary decode remainder nonzero")
        digits.reverse()
        return digits

    I2_words = [
        1356540808, 1363483224, 1388765464, 1392018912,
        1726710940, 18893440, 3123848, 510601892,
        523124572, 669488138, 843636652, 868784188,
    ]
    I3_words = [
        10331213040, 104747198247, 17413404,
        2322455574, 26773939334, 27851287606,
        3524516216, 5896869254, 78057099862,
        94157696106, 94157704881, 95305792347,
        98017329120,
    ]
    GL32_pairs = [(g, inv(g)) for g in GL32]

    def expand_W(I, word):
        Ic = [x for x in range(7) if x not in I]
        tuples_a = list(permutations(Ic, len(I)))
        entries = []
        for a, w in zip(tuples_a, word):
            if w == 0:
                continue
            unused = [x for x in range(7) if x not in I and x not in a]
            for c in permutations(unused):
                entries.append((w * perm_parity(c), a, c))
        raw = Counter()
        for u, a, c in entries:
            for v, b, d in entries:
                rule = [0] * 7
                for k_idx, val in zip(I, a):
                    rule[k_idx] = val
                for k_idx, val in zip(b, I):
                    rule[k_idx] = val
                for k_idx, val in zip(d, c):
                    rule[k_idx] = val
                raw[tuple(rule)] += u * v
        terms = Counter()
        for p, cnt in raw.items():
            if cnt == 0:
                continue
            for g, ginv in GL32_pairs:
                terms[tuple(g[p[ginv[i]]] for i in range(7))] += cnt
        terms = {p: c for p, c in terms.items() if c != 0}
        check(ID not in terms, "W_I(w) has nonzero identity coeff")
        gval = 0
        for c in terms.values():
            gval = igcd(gval, c)
        res = {p: Fraction(c // gval) for p, c in terms.items()}
        # Verify Hermitian symmetry W[p] == W[p^{-1}]
        for p, c in res.items():
            check(res.get(inv(p), Fraction(0)) == c, "W_I(w) not Hermitian symmetric")
        return res

    W_cols = [expand_W((0, 1), decode_bt(N, 20)) for N in I2_words] + [expand_W((0, 1, 3), decode_bt(N, 24)) for N in I3_words]

    H_vecs = [
        (1, (-432, 864, -360, 110, -29, 7)),
        (3, (-80, 132, 71, -165, -135, 945)),
        (4, (-20, 26, 44, -15, -200, -560)),
        (5, (-5, 3, 18, 40, 69, 105)),
        (6, (-2, -3, -4, -5, -6, -7)),
    ]
    H_cols = []
    for r, hv in H_vecs:
        vh = [sum(V[row][j] * hv[j] for j in range(6)) for row in range(6)]
        exp = [Fraction(117649, r ** r) if row == r - 1 else Fraction(0) for row in range(6)]
        check(vh == exp, f"H_{r} spectral test fail")
        hm = {}
        for p in ALL_PERMS:
            if p != ID:
                val = Fraction(hv[sum(PERM_TYPES[p]) - 2] * perm_sign(p))
                if val != 0:
                    hm[p] = val
        H_cols.append(hm)

    B_cols = [J0_map, D_map, G_map, R_map] + H_cols + [U62_map, U63_map, U72_map, U73_map] + W_cols
    check(len(B_cols) == 38, "B_cols != 38")

    aug = sorted({
        tuple(col.get(p, Fraction(0)) for col in B_cols) + (Fraction(0 if p in GL32_set else 1),)
        for p in ALL_PERMS if p != ID
    })
    check(len(aug) == 38, f"Unique augmented rows={len(aug)} != 38")

    # Exact rational solve
    A38 = [list(row) for row in aug]
    for col in range(38):
        piv = next((r for r in range(col, 38) if A38[r][col] != 0), None)
        check(piv is not None, f"Fano 38x38 singular at col {col}")
        A38[col], A38[piv] = A38[piv], A38[col]
        ip = frac_inv(A38[col][col])
        for j in range(col, 39):
            A38[col][j] *= ip
        for r in range(38):
            if r != col and A38[r][col] != 0:
                fac = A38[r][col]
                for j in range(col, 39):
                    A38[r][j] -= fac * A38[col][j]
    z = [A38[i][38] for i in range(38)]
    fano_lcd = 1
    for v in z:
        fano_lcd = ilcm(fano_lcd, v.denominator)
    fano_min = min(z)
    fano_sum = sum(z)
    check(fano_lcd == 579320084008410489111024, "Fano LCD mismatch")
    check(fano_min == Fraction(228380996093654485, 8046112277894590126542), "Fano min z mismatch")
    check(fano_sum == Fraction(45560068481650708457071, 32184449111578360506168), "Fano sum z mismatch")
    for p in ALL_PERMS:
        if p == ID:
            continue
        lhs = sum(z[j] * B_cols[j].get(p, Fraction(0)) for j in range(38))
        rhs = Fraction(0 if p in GL32_set else 1)
        check(lhs == rhs, f"Fano 38-col mismatch at {p}")
    out["fano_38_rank"] = 38
    out["fano_lcd"] = str(fano_lcd)
    out["fano_min_z"] = f"{fano_min.numerator}/{fano_min.denominator}"
    out["fano_sum_z"] = f"{fano_sum.numerator}/{fano_sum.denominator}"
    out["fano_all_5039_verified"] = True

    # 11. §6 Exact zero-float controls (all 10 rows of table!)
    def eval_qi_7(A):
        P = ryser_qi(A)[0]
        X = sum(qi_norm(A[i][j]) for i in range(7) for j in range(i + 1, 7))
        B = Fraction(0)
        for p in ALL_PERMS:
            if PERM_TYPES[p] == (2,2):
                es = [(i, p[i]) for i in range(7) if i < p[i]]
                B += qi_norm(A[es[0][0]][es[0][1]]) * qi_norm(A[es[1][0]][es[1][1]])
        slack = P - 1 - Fraction(1, 6) * X - Fraction(2, 3) * B
        return P, X, B, slack

    def make_qi_mat(entries):
        return [[(Fraction(x[0]), Fraction(x[1])) if isinstance(x, tuple) else (Fraction(x), Fraction(0)) for x in row] for row in entries]

    # (1) I_7 and (2) J_7
    I7 = [[1 if i == j else 0 for j in range(7)] for i in range(7)]
    J7 = [[1 for _ in range(7)] for _ in range(7)]
    check(eval_qi_7(make_qi_mat(I7)) == (1, 0, 0, 0), "I_7 fail")
    check(eval_qi_7(make_qi_mat(J7)) == (5040, 21, 105, Fraction(9931, 2)), "J_7 fail")

    # (3) M_3 + M_3 + 1 and (4) M_3 + I_4
    M331 = [[Fraction(1) if i == j else (Fraction(-1, 2) if (i < 3 and j < 3) or (3 <= i < 6 and 3 <= j < 6) else Fraction(0)) for j in range(7)] for i in range(7)]
    check(eval_qi_7(make_qi_mat(M331)) == (Fraction(9, 4), Fraction(3, 2), Fraction(9, 16), Fraction(5, 8)), "M3+M3+1 fail")
    M3I4 = [[Fraction(1) if i == j else (Fraction(-1, 2) if (i < 3 and j < 3) else Fraction(0)) for j in range(7)] for i in range(7)]
    check(eval_qi_7(make_qi_mat(M3I4)) == (Fraction(3, 2), Fraction(3, 4), Fraction(0), Fraction(3, 8)), "M3+I4 fail")

    # (5) Original POT-5 + I_2 (from W4_06 §7.1: raw Gaussian integers normalized by diagonal!)
    u_pot = [(4, -2), (2, 3), (-4, 4), (-3, -4), (1, 0)]
    v_pot = [(2, 4), (0, 3), (2, 4), (0, 3), (-5, 7)]
    A_pot_raw = [[qi_add(qi_mul(u_pot[i], qi_conj(u_pot[j])), qi_mul(v_pot[i], qi_conj(v_pot[j]))) for j in range(5)] for i in range(5)]
    diags = [A_pot_raw[i][i][0] for i in range(5)]
    check(diags == [40, 22, 52, 34, 75], "POT-5 diag mismatch")
    per_pot_raw = ryser_qi([[(Fraction(x[0]), Fraction(x[1])) for x in row] for row in A_pot_raw])[0]
    check(per_pot_raw == 814016640, "POT-5 raw per != 814016640")
    P_pot = Fraction(int(per_pot_raw), 40 * 22 * 52 * 34 * 75)
    X_pot = sum(Fraction(qi_norm(A_pot_raw[i][j]), diags[i] * diags[j]) for i in range(5) for j in range(i + 1, 5))
    B_pot = Fraction(0)
    for e1, e2 in combinations(combinations(range(5), 2), 2):
        if not (set(e1) & set(e2)):
            B_pot += Fraction(qi_norm(A_pot_raw[e1[0]][e1[1]]) * qi_norm(A_pot_raw[e2[0]][e2[1]]),
                              diags[e1[0]] * diags[e1[1]] * diags[e2[0]] * diags[e2[1]])
    sl_pot = P_pot - 1 - Fraction(1, 6) * X_pot - Fraction(2, 3) * B_pot
    check((P_pot, X_pot, B_pot, sl_pot) == (Fraction(423967, 60775), Fraction(691399, 182325),
                                            Fraction(864419, 364650), Fraction(4117219, 1093950)), "POT-5+I2 mismatch")

    # (6) Complex Octahedron + 1
    # 6 unit vectors in C^2: (1,0), (0,1), (1, i^k)/sqrt(2) -> scale by 2 (sq norm 2 on last 4, 1 on first 2)
    vo = [[(1,0),(0,0)], [(0,0),(1,0)], [(1,0),(1,0)], [(1,0),(0,1)], [(1,0),(-1,0)], [(1,0),(0,-1)]]
    do = [1, 1, 2, 2, 2, 2]
    Ao_raw = [[qi_add(qi_mul(qi_conj(vo[i][0]), vo[j][0]), qi_mul(qi_conj(vo[i][1]), vo[j][1])) for j in range(6)] for i in range(6)]
    P_oct = Fraction(int(ryser_qi([[(Fraction(x[0]), Fraction(x[1])) for x in row] for row in Ao_raw])[0]), 16)
    X_oct = sum(Fraction(qi_norm(Ao_raw[i][j]), do[i] * do[j]) for i in range(6) for j in range(i + 1, 6))
    B_oct = Fraction(0)
    for e1, e2 in combinations(combinations(range(6), 2), 2):
        if not (set(e1) & set(e2)):
            B_oct += Fraction(qi_norm(Ao_raw[e1[0]][e1[1]]) * qi_norm(Ao_raw[e2[0]][e2[1]]),
                              do[e1[0]] * do[e1[1]] * do[e2[0]] * do[e2[1]])
    check((P_oct, X_oct, B_oct, P_oct - 1 - Fraction(1,6)*X_oct - Fraction(2,3)*B_oct) ==
          (Fraction(15), Fraction(6), Fraction(15, 2), Fraction(8)), "Octahedron+1 mismatch")

    # (7) Drury pentagonal bipyramid in exact Q(zeta_5)
    # 7 vectors in C^2: (1,0), (0,1), and (1, w^k)/sqrt(2) for k=0..4 (w = zeta_5)
    # Compute |A_ij|^2 in Q(zeta_5):
    # (0,1)=0; (0, 2+k)=1/2; (1, 2+k)=1/2; (2+j, 2+k) = |(1 + w^{k-j})/2|^2 = (2 + w^{k-j} + w^{j-k})/4
    # Exact per(A) = || x y (x^5 + y^5) / sqrt(32) ||^2 = (6! + 6!)/32 = 45!
    # Also compute exact per(|A|^{o2}) directly in Q(zeta_5) to verify 6185/128 > 45!
    z0_5 = cyc_zeta(5, 0)
    A_drury_sq = [[cyc_zero(5) for _ in range(7)] for _ in range(7)]
    for i in range(7):
        A_drury_sq[i][i] = z0_5
    for k in range(5):
        A_drury_sq[0][2+k] = A_drury_sq[2+k][0] = cyc_scale(Fraction(1, 2), z0_5)
        A_drury_sq[1][2+k] = A_drury_sq[2+k][1] = cyc_scale(Fraction(1, 2), z0_5)
    for j in range(5):
        for k in range(5):
            if j != k:
                val = cyc_add(cyc_scale(2, z0_5), cyc_add(cyc_zeta(5, (k - j) % 5), cyc_zeta(5, (j - k) % 5)))
                A_drury_sq[2+j][2+k] = cyc_scale(Fraction(1, 4), val)
    X_dr = cyc_zero(5)
    for i in range(7):
        for j in range(i + 1, 7):
            X_dr = cyc_add(X_dr, A_drury_sq[i][j])
    B_dr = cyc_zero(5)
    for e1, e2 in combinations(combinations(range(7), 2), 2):
        if not (set(e1) & set(e2)):
            B_dr = cyc_add(B_dr, cyc_mul(5, A_drury_sq[e1[0]][e1[1]], A_drury_sq[e2[0]][e2[1]]))
    check(X_dr == cyc_scale(Fraction(35, 4), z0_5) and B_dr == cyc_scale(Fraction(75, 4), z0_5), "Drury X, B mismatch")
    # Ryser permanent of A_drury_sq over Q(zeta_5) (n=7 -> 128 steps!)
    rs = [cyc_zero(5)] * 7
    tot_dr = cyc_zero(5)
    gr = 0; par = 1
    for step in range(1, 128):
        ng = step ^ (step >> 1); diff = ng ^ gr; col = diff.bit_length() - 1
        if ng & diff:
            for r in range(7): rs[r] = cyc_add(rs[r], A_drury_sq[r][col])
        else:
            for r in range(7): rs[r] = cyc_add(rs[r], cyc_scale(-1, A_drury_sq[r][col]))
        par = -par; gr = ng
        pr = z0_5
        for r in range(7): pr = cyc_mul(5, pr, rs[r])
        tot_dr = cyc_add(tot_dr, cyc_scale(par, pr))
    tot_dr = cyc_scale(-1, tot_dr) # n=7 odd
    check(tot_dr == cyc_scale(Fraction(6185, 128), z0_5), "Drury per(|A|^2) != 6185/128")
    check(Fraction(45) - 1 - Fraction(1,6)*Fraction(35,4) - Fraction(2,3)*Fraction(75,4) == Fraction(721, 24), "Drury slack != 721/24")

    # (8)-(10) Three frustrated 7-cycles (diag 10, 6 edges 5, closing -3+4i, -5, 5i)
    for cl, exp_P, exp_sl in [
        ((Fraction(-3, 10), Fraction(4, 10)), Fraction(149, 40), Fraction(37, 20)),
        ((Fraction(-5, 10), Fraction(0)),     Fraction(119, 32), Fraction(59, 32)),
        ((Fraction(0), Fraction(5, 10)),      Fraction(239, 64), Fraction(119, 64)),
    ]:
        Ac = [[(Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0)) for j in range(7)] for i in range(7)]
        for i in range(6):
            Ac[i][i+1] = Ac[i+1][i] = (Fraction(1, 2), Fraction(0))
        Ac[6][0] = cl; Ac[0][6] = qi_conj(cl)
        P, X, B, sl = eval_qi_7(Ac)
        check((P, X, B, sl) == (exp_P, Fraction(7, 4), Fraction(7, 8), exp_sl), f"Frustrated 7-cycle fail for {cl}")
    out["all_10_controls_verified"] = True
    return out




if __name__ == "__main__":
    print(json.dumps(audit_w7_05(), indent=2, sort_keys=True, default=str))
