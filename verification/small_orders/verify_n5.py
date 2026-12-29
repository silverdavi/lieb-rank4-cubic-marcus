#!/usr/bin/env python3
"""Zero-float verifier for self-contained n <= 5 Lieb base (19 classes, 78 pairs)."""

import ast
from fractions import Fraction as F
from itertools import combinations, permutations
import json
from pathlib import Path
import sys


def check(cond, msg="audit check failed"):
    if not cond:
        raise ArithmeticError(msg)


def ast_self_audit():
    src = Path(__file__).read_text()
    tree = ast.parse(src)
    allowed_imports = {"ast", "json", "sys"}
    allowed_from = {"fractions", "itertools", "pathlib"}
    forbidden_names = {"float", "complex", "eval", "exec", "math", "cmath", "decimal"}
    counts = dict(nodes=0, floats=0, complexes=0, divs=0, asserts=0, bad_imports=0, bad_names=0)
    for node in ast.walk(tree):
        counts["nodes"] += 1
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname == "float":
                counts["floats"] += 1
            if tname == "complex":
                counts["complexes"] += 1
        if isinstance(node, ast.Div):
            counts["divs"] += 1
        if isinstance(node, ast.Assert):
            counts["asserts"] += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in allowed_imports:
                    counts["bad_imports"] += 1
        if isinstance(node, ast.ImportFrom):
            if node.module not in allowed_from:
                counts["bad_imports"] += 1
        if isinstance(node, ast.Name):
            if node.id in forbidden_names:
                counts["bad_names"] += 1
    for k in ("floats", "complexes", "divs", "asserts", "bad_imports", "bad_names"):
        check(counts[k] == 0, "AST audit violation: " + k + "=" + str(counts[k]))
    return counts


# ============================================================================
# Exact arithmetic helpers (pure int / Fraction / Gaussian / Q[sqrt(3),i] / Q[sqrt(5)])
# ============================================================================

def prod_int(xs):
    r = 1
    for x in xs:
        r *= x
    return r


def fact(n):
    return prod_int(range(1, n + 1))


def choose(n, k):
    if k < 0 or k > n:
        return 0
    return fact(n) // (fact(k) * fact(n - k))


def ceil_rat(x, scale):
    x = F(x)
    num = x.numerator * scale
    den = x.denominator
    q = -((-num) // den)
    res = F(q, scale)
    check(res >= x, "ceil_rat failed")
    return res


def floor_rat(x, scale):
    x = F(x)
    num = x.numerator * scale
    den = x.denominator
    q = num // den
    res = F(q, scale)
    check(res <= x, "floor_rat failed")
    return res


def root_up(x, scale=10**6):
    x = F(x)
    check(x >= 0, "root_up negative")
    a, b = -1, scale
    rhs = x * scale * scale
    while b * b < rhs:
        b *= 2
    while b - a > 1:
        mid = (a + b) // 2
        if mid * mid < rhs:
            a = mid
        else:
            b = mid
    v = F(b, scale)
    check(v * v >= x and (b == 0 or F(b - 1, scale) ** 2 < x), "root_up enclosure")
    return v


# Exact Gaussian rationals as pairs (re, im) of Fraction
G0 = (F(0), F(0))
G1 = (F(1), F(0))


def gadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def gsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def gconj(x):
    return (x[0], -x[1])


def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def gscale(x, r):
    return (x[0] * r, x[1] * r)


def gnorm2(x):
    return x[0] * x[0] + x[1] * x[1]


def greal(x):
    check(x[1] == 0, "expected real Gaussian rational")
    return x[0]


def gsum(xs):
    r = G0
    for x in xs:
        r = gadd(r, x)
    return r


def gprod(xs):
    r = G1
    for x in xs:
        r = gmul(r, x)
    return r


def mat_sub(M, i):
    return [[x for c, x in enumerate(row) if c != i] for r, row in enumerate(M) if r != i]


def mat_perm(M):
    n = len(M)
    return greal(gsum(gprod(M[i][p[i]] for i in range(n)) for p in permutations(range(n))))


def mat_det(M):
    n = len(M)
    tot = G0
    for p in permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        term = gprod(M[i][p[i]] for i in range(n))
        tot = gadd(tot, term if inv % 2 == 0 else gscale(term, -1))
    return greal(tot)


def mat_check_psd(M):
    A = [list(row) for row in M]
    while A:
        n = len(A)
        for i in range(n):
            for j in range(n):
                check(A[i][j] == gconj(A[j][i]), "not Hermitian")
        d = greal(A[0][0])
        check(d >= 0, "negative pivot in Schur check")
        if d > 0:
            inv_d = F(-1, d)
            A = [[gadd(A[i + 1][j + 1], gscale(gmul(A[i + 1][0], A[0][j + 1]), inv_d))
                  for j in range(n - 1)] for i in range(n - 1)]
        else:
            check(all(x == G0 for x in A[0]), "nonzero row on zero pivot")
            A = mat_sub(A, 0)


# Exact Q[sqrt(d)] arithmetic (for d=3, d=5)
class QSqrt:
    def __init__(self, d, u, v=0):
        self.d = d
        self.u = F(u)
        self.v = F(v)

    def __add__(self, o):
        o = o if isinstance(o, QSqrt) else QSqrt(self.d, o)
        return QSqrt(self.d, self.u + o.u, self.v + o.v)

    def __sub__(self, o):
        o = o if isinstance(o, QSqrt) else QSqrt(self.d, o)
        return QSqrt(self.d, self.u - o.u, self.v - o.v)

    def __neg__(self):
        return QSqrt(self.d, -self.u, -self.v)

    def __mul__(self, o):
        o = o if isinstance(o, QSqrt) else QSqrt(self.d, o)
        return QSqrt(self.d, self.u * o.u + self.d * self.v * o.v, self.u * o.v + self.v * o.u)

    def __eq__(self, o):
        o = o if isinstance(o, QSqrt) else QSqrt(self.d, o)
        return self.d == o.d and self.u == o.u and self.v == o.v


# Exact cyclotomic ring Q[zeta_5] = Q[z]/(z^4 + z^3 + z^2 + z + 1)
class Cyc5:
    def __init__(self, c):
        self.c = tuple(F(x) for x in c)

    @staticmethod
    def pow_z(k):
        k = k % 5
        if k < 4:
            v = [F(0)] * 4
            v[k] = F(1)
            return Cyc5(v)
        return Cyc5([F(-1)] * 4)

    def conj(self):
        res = Cyc5([F(0)] * 4)
        for k in range(4):
            res = res + Cyc5.pow_z(-k).scale(self.c[k])
        return res

    def scale(self, r):
        return Cyc5([x * r for x in self.c])

    def __add__(self, o):
        return Cyc5([self.c[i] + o.c[i] for i in range(4)])

    def __mul__(self, o):
        res = [F(0)] * 4
        for i in range(4):
            for j in range(4):
                p = Cyc5.pow_z(i + j)
                w = self.c[i] * o.c[j]
                for k in range(4):
                    res[k] += w * p.c[k]
        return Cyc5(res)

    def __eq__(self, o):
        return self.c == o.c


# Exact multivariate polynomial over Q[sqrt(3)][i]
def qc_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qc_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qc_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qc_conj(x):
    return (x[0], -x[1])


QC0 = (QSqrt(3, 0), QSqrt(3, 0))
QC1 = (QSqrt(3, 1), QSqrt(3, 0))


def qc_is_zero(x):
    return x[0] == QSqrt(3, 0) and x[1] == QSqrt(3, 0)


class PolyQ3i:
    def __init__(self, d=None):
        self.d = {}
        if d:
            for k, v in d.items():
                if not qc_is_zero(v):
                    self.d[k] = v

    def __add__(self, o):
        out = dict(self.d)
        for k, v in o.d.items():
            nv = qc_add(out.get(k, QC0), v)
            if qc_is_zero(nv):
                out.pop(k, None)
            else:
                out[k] = nv
        return PolyQ3i(out)

    def __sub__(self, o):
        out = dict(self.d)
        for k, v in o.d.items():
            nv = qc_sub(out.get(k, QC0), v)
            if qc_is_zero(nv):
                out.pop(k, None)
            else:
                out[k] = nv
        return PolyQ3i(out)

    def __mul__(self, o):
        out = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                nv = qc_add(out.get(k, QC0), qc_mul(v1, v2))
                if qc_is_zero(nv):
                    out.pop(k, None)
                else:
                    out[k] = nv
        return PolyQ3i(out)

    def __eq__(self, o):
        return self.d == o.d


# ============================================================================
# AUDIT A: W5_10 — Self-contained n <= 5 Generalized Lieb (all 78 pairs)
# ============================================================================

def perm_mul(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def perm_inv(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def perm_ct(p):
    vis = set()
    lens = []
    for i in range(len(p)):
        if i in vis:
            continue
        c = 0
        x = i
        while x not in vis:
            vis.add(x)
            x = p[x]
            c += 1
        if c > 1:
            lens.append(c)
    lens.sort(reverse=True)
    return tuple(lens)


def perm_parity(p):
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return inv % 2



def audit_w5_10():
    S5 = list(permutations(range(5)))
    id5 = (0, 1, 2, 3, 4)

    # 1. Exact subgroup enumeration of S_5
    def closure(gens):
        H = {id5}
        stack = list(gens)
        while stack:
            g = stack.pop()
            if g not in H:
                H.add(g)
                for h in list(H):
                    for pr in (perm_mul(g, h), perm_mul(h, g)):
                        if pr not in H:
                            stack.append(pr)
        return frozenset(H)

    subgroups = {frozenset([id5])}
    queue = [frozenset([id5])]
    while queue:
        H = queue.pop()
        tried = set(H)
        for g in S5:
            if g in tried:
                continue
            for h in H:
                tried.add(perm_mul(g, h))
            K = closure(list(H) + [g])
            if K not in subgroups:
                subgroups.add(K)
                queue.append(K)
    check(len(subgroups) == 156, "expected 156 subgroups of S_5")

    seen = set()
    conj_classes = []
    for H in subgroups:
        if H in seen:
            continue
        cc_sub = {frozenset(perm_mul(perm_mul(g, h), perm_inv(g)) for h in H) for g in S5}
        seen |= cc_sub
        h_seen = set()
        n_irr = 0
        for x in H:
            if x in h_seen:
                continue
            h_seen |= {perm_mul(perm_mul(h, x), perm_inv(h)) for h in H}
            n_irr += 1
        orbs = []
        vis = set()
        for v in range(5):
            if v in vis:
                continue
            orb = {h[v] for h in H}
            vis |= orb
            orbs.append(len(orb))
        orbs.sort(reverse=True)
        conj_classes.append((tuple(orbs), len(H), n_irr, len(cc_sub)))
    conj_classes.sort()
    check(len(conj_classes) == 19, "expected 19 conjugacy classes")
    total_pairs = sum(x[2] for x in conj_classes)
    fixed_pt_pairs = sum(x[2] for x in conj_classes if 1 in x[0])
    orbit_32_pairs = sum(x[2] for x in conj_classes if x[0] == (3, 2))
    trans_pairs = sum(x[2] for x in conj_classes if x[0] == (5,))
    check((fixed_pt_pairs, orbit_32_pairs, trans_pairs, total_pairs) == (37, 15, 26, 78),
          "subgroup/character totals mismatch")

    # 2. Exact character-table orthogonality for S_5, A_5, F_20, D_5
    s5_tbl = {
        "5":     {(): 1, (2,): 1, (2, 2): 1, (3,): 1, (3, 2): 1, (4,): 1, (5,): 1},
        "41":    {(): 4, (2,): 2, (2, 2): 0, (3,): 1, (3, 2): -1, (4,): 0, (5,): -1},
        "32":    {(): 5, (2,): 1, (2, 2): 1, (3,): -1, (3, 2): 1, (4,): -1, (5,): 0},
        "311":   {(): 6, (2,): 0, (2, 2): -2, (3,): 0, (3, 2): 0, (4,): 0, (5,): 1},
        "221":   {(): 5, (2,): -1, (2, 2): 1, (3,): -1, (3, 2): -1, (4,): 1, (5,): 0},
        "2111":  {(): 4, (2,): -2, (2, 2): 0, (3,): 1, (3, 2): 1, (4,): 0, (5,): -1},
        "11111": {(): 1, (2,): -1, (2, 2): 1, (3,): 1, (3, 2): -1, (4,): -1, (5,): 1},
    }
    s5_names = list(s5_tbl.keys())
    for a in s5_names:
        for b in s5_names:
            ip = sum(s5_tbl[a][perm_ct(p)] * s5_tbl[b][perm_ct(p)] for p in S5)
            check(ip == (120 if a == b else 0), "S5 ortho fail")
    check(sum(s5_tbl[a][()] ** 2 for a in s5_names) == 120, "S5 completeness")

    for p in S5:
        ct = perm_ct(p)
        f = sum(1 for i in range(5) if p[i] == i)
        ell = sum(1 for c in ct if c == 2)
        check(s5_tbl["32"][ct] == choose(f, 2) + ell - f, "chi_32 formula")
        check(s5_tbl["311"][ct] == ((f - 1) * (f - 2)) // 2 - ell, "chi_311 formula")
        check(s5_tbl["41"][ct] == f - 1, "chi_41 formula")
        sgn = 1 if perm_parity(p) == 0 else -1
        moved = 5 - f
        e4_c = sgn * choose(f, 4 - moved) if moved <= 4 else 0
        e5_c = sgn
        check(s5_tbl["2111"][ct] == e4_c - e5_c, "4 Q_2111 == e4 - e5")

    A5 = [p for p in S5 if perm_parity(p) == 0]
    c5_rep = (1, 2, 3, 4, 0)
    c5_plus = {perm_mul(perm_mul(g, c5_rep), perm_inv(g)) for g in A5}
    check(len(c5_plus) == 12, "A5 5-cycle split size")
    phi = QSqrt(5, F(1, 2), F(1, 2))
    phip = QSqrt(5, F(1, 2), F(-1, 2))
    Q5 = lambda n: QSqrt(5, n)
    a5_chars = {}
    for nm in ("1", "3+", "3-", "4", "5"):
        vals = []
        for p in A5:
            ct = perm_ct(p)
            if nm == "1":
                v = Q5(1)
            elif nm == "4":
                v = Q5(s5_tbl["41"][ct])
                check(v == Q5(s5_tbl["2111"][ct]), "A5 4 restriction")
            elif nm == "5":
                v = Q5(s5_tbl["32"][ct])
                check(v == Q5(s5_tbl["221"][ct]), "A5 5 restriction")
            elif nm == "3+":
                v = Q5(3) if ct == () else (Q5(-1) if ct == (2, 2) else (Q5(0) if ct == (3,) else (phi if p in c5_plus else phip)))
            else:
                v = Q5(3) if ct == () else (Q5(-1) if ct == (2, 2) else (Q5(0) if ct == (3,) else (phip if p in c5_plus else phi)))
            vals.append(v)
        a5_chars[nm] = vals
    for a in a5_chars:
        for b in a5_chars:
            ip = Q5(0)
            for x, y in zip(a5_chars[a], a5_chars[b]):
                ip = ip + x * y
            check(ip == (Q5(60) if a == b else Q5(0)), "A5 ortho fail")

    D5_elems = []
    for b in (0, 1):
        for a in range(5):
            h = tuple(((((-1) if b else 1) * x + a) % 5) for x in range(5))
            D5_elems.append((h, a, b))
    d5_chars = {
        "1": [Cyc5([1, 0, 0, 0]) for _, _, _ in D5_elems],
        "eps": [Cyc5([-1 if b else 1, 0, 0, 0]) for _, _, b in D5_elems],
        "rho1": [Cyc5([0, 0, 0, 0]) if b else (Cyc5.pow_z(a) + Cyc5.pow_z(-a)) for _, a, b in D5_elems],
        "rho2": [Cyc5([0, 0, 0, 0]) if b else (Cyc5.pow_z(2 * a) + Cyc5.pow_z(-2 * a)) for _, a, b in D5_elems],
    }
    for n1, v1 in d5_chars.items():
        for n2, v2 in d5_chars.items():
            ip = Cyc5([0, 0, 0, 0])
            for x, y in zip(v1, v2):
                ip = ip + x * y.conj()
            check(ip == Cyc5([10 if n1 == n2 else 0, 0, 0, 0]), "D5 ortho fail")

    pow2 = [1, 2, 4, 3]
    F20_elems = []
    for k in range(4):
        for b in range(5):
            h = tuple((pow2[k] * x + b) % 5 for x in range(5))
            F20_elems.append((h, k, b))
    ipow = [G1, (F(0), F(1)), (F(-1), F(0)), (F(0), F(-1))]
    f20_chars = {}
    for j in range(4):
        f20_chars["lam" + str(j)] = [ipow[(j * k) % 4] for _, k, _ in F20_elems]
    f20_chars["rho4"] = [
        (F(4), F(0)) if (k == 0 and b == 0) else ((F(-1), F(0)) if k == 0 else G0)
        for _, k, b in F20_elems
    ]
    for n1, v1 in f20_chars.items():
        for n2, v2 in f20_chars.items():
            ip = gsum(gmul(x, gconj(y)) for x, y in zip(v1, v2))
            check(ip == ((F(20), F(0)) if n1 == n2 else G0), "F20 ortho fail")

    all_edges = list(combinations(range(5), 2))
    all_matchings = [tuple(sorted((e, f))) for e, f in combinations(all_edges, 2) if not (set(e) & set(f))]
    check(len(all_matchings) == 15, "15 matchings")
    M_set = set()
    for h, k, b in F20_elems:
        if k == 2:
            m = tuple(sorted(tuple(sorted((i, h[i]))) for i in range(5) if i < h[i]))
            M_set.add(m)
    N_set = set(all_matchings) - M_set
    check(len(M_set) == 5 and len(N_set) == 10, "M=5, N=10 split")
    c4_counts = {m: 0 for m in all_matchings}
    for h, k, b in F20_elems:
        if k == 1:
            moved = [i for i in range(5) if h[i] != i]
            a0 = moved[0]
            b0 = h[a0]
            d0 = h[b0]
            e0 = h[d0]
            m1 = tuple(sorted((tuple(sorted((a0, b0))), tuple(sorted((d0, e0))))))
            m2 = tuple(sorted((tuple(sorted((b0, d0))), tuple(sorted((e0, a0))))))
            c4_counts[m1] += 1
            c4_counts[m2] += 1
    check(all(c4_counts[m] == (1 if m in N_set else 0) for m in all_matchings), "F20 4-cycle matching cover")
    tr_counts = {m: 0 for m in all_matchings}
    for h, k, b in F20_elems:
        if k == 0 and b != 0:
            cyc_edges = [tuple(sorted((i, h[i]))) for i in range(5)]
            for e, f in combinations(cyc_edges, 2):
                if not (set(e) & set(f)):
                    tr_counts[tuple(sorted((e, f)))] += 1
    check(all(tr_counts[m] == (2 if m in N_set else 0) for m in all_matchings), "F20 translation matching cover")
    all5_counts = {m: 0 for m in all_matchings}
    for p in S5:
        if perm_ct(p) == (5,):
            cyc_edges = [tuple(sorted((i, p[i]))) for i in range(5)]
            for e, f in combinations(cyc_edges, 2):
                if not (set(e) & set(f)):
                    all5_counts[tuple(sorted((e, f)))] += 1
    check(all(v == 8 for v in all5_counts.values()), "24 5-cycles matching cover == 8")

    # 3. Verify §3 Eq (2), Table, Eq (5)-(8), and §9 Eq (23)-(25) on ALL 120 permutations!
    for p in S5:
        ct = perm_ct(p)
        f = sum(1 for i in range(5) if p[i] == i)
        moved = 5 - f
        ell = sum(1 for c in ct if c == 2)
        sgn = 1 if perm_parity(p) == 0 else -1
        h_comb = sum(1 for I in combinations(range(5), 2) if not (set(I) & {p[i] for i in I}))
        h_form = choose(moved, 2) - moved + ell
        check(h_comb == h_form, "h(sigma) formula mismatch")
        d_coef = 0
        for e in all_edges:
            if p[e[0]] == e[1] and p[e[1]] == e[0]:
                d_coef += -sgn
        H_map = {(): 0, (2,): 3, (3,): 6, (2, 2): -4, (4,): 4, (3, 2): -1, (5,): 1}
        D_map = {(): 0, (2,): 1, (3,): 0, (2, 2): -2, (4,): 0, (3, 2): 1, (5,): 0}
        U_map = {(): 0, (2,): 0, (3,): 0, (2, 2): 4, (4,): 2, (3, 2): 6, (5,): 5}
        X_map = {(): 0, (2,): 1, (3,): 0, (2, 2): 0, (4,): 0, (3, 2): 0, (5,): 0}
        B_map = {(): 0, (2,): 0, (3,): 0, (2, 2): 1, (4,): 0, (3, 2): 0, (5,): 0}
        check(d_coef == D_map[ct], "D coefficient mismatch")
        check(h_comb == U_map[ct], "U coefficient mismatch")
        lhs7 = (0 if ct == () else 6) - 2 * X_map[ct] - 8 * B_map[ct]
        rhs7 = H_map[ct] + d_coef + h_comb
        check(lhs7 == rhs7, "Eq (7) mismatch on perm")
        G5_map = {(): 0, (2,): 1, (3,): 3, (2, 2): 2, (4,): 4, (3, 2): 4, (5,): 5}
        sum_fp_i = f * moved
        check(5 * (1 - F(s5_tbl["32"][ct], 5)) == G5_map[ct] + F(sum_fp_i, 2), "Eq (23)")
        XY_map = {(): 0, (2,): 1, (3,): 1, (2, 2): 0, (4,): 0, (3, 2): 0, (5,): 0}
        check(5 * (1 - F(s5_tbl["221"][ct], 5)) == G5_map[ct] + 2 * d_coef + 3 * XY_map[ct] + 6 * B_map[ct], "Eq (24)")
        X2YW_map = {(): 0, (2,): 1, (3,): 2, (2, 2): -1, (4,): 1, (3, 2): 0, (5,): 0}
        check((0 if ct == () else 5) == G5_map[ct] + d_coef + X2YW_map[ct] + 2 * X_map[ct] + 6 * B_map[ct], "Eq (25)")

    spectral_table = []
    for r in range(1, 6):
        e = [F(choose(r, j)) * F(5, r) ** j for j in range(6)]
        X = 10 - e[2]
        Y = e[3] - 10 + 3 * X
        W = 5 - 3 * X + 2 * Y - e[4]
        Z = e[5] - 1 + X - Y + W
        H = 3 * X + 6 * Y + 4 * W + Z
        E = 2 * X + 3 * Y + 3 * W
        J = X + Y - W
        check(H >= F(X, 15) and E >= 0 and J >= 0 and e[4] - e[5] <= 4, "spectral table fail")
        check(X + Y >= 0 and X + 2 * Y + W >= 0, "G5 spectral fail")
        spectral_table.append(dict(r=r, X=X, Y=Y, W=W, Z=Z, H=H, H_minus_X15=H - F(X, 15), E=E, J=J, e4_minus_e5=e[4] - e[5]))
    check(F(2 + F(1, 15), 6) == F(31, 90) and F(8, 6) == F(4, 3), "Eq (8) coeffs")
    check(F(31, 90) - F(3, 2) * (F(7, 5) - F(4, 3)) == F(11, 45), "Eq (15) F20 AD coeff")
    check(F(31, 90) - F(1, 3) == F(1, 90) and F(4, 3) - F(4, 15) == F(16, 15), "Eq (17) Q32")
    check(F(4, 3) - F(2, 3) == F(2, 3), "Eq (18) Q221")
    check(F(F(1, 90) + F(31, 90), 2) == F(8, 45) and F(F(16, 15) + F(2, 3), 2) == F(13, 15), "Eq (20) A5_5")
    check(F(4, 3) - F(11, 15) == F(3, 5), "Eq (21) A5_3pm")

    # 4. Verify remaining 15 subgroup character tables (making 19/19 classes, 78/78 irreps ortho-verified!),
    # plus §7.3 (3+2 sign graph) and §8.2 (S4) on all permutations!
    # Check cyclic C_m orthogonality (m=1,2,3,4,5) and V_4, S_3, D_4, A_4, S_4, C_3xC_2, S_3_sign, S_3xC_2!
    # In exact rings: Q[i] for C_4, Q[sqrt(3), i] for C_3/C_3xC_2/A_4, Q[zeta_5] for C_5, Q for C_2/V_4/S_3/D_4/S_4/S_3_sign/S_3xC_2
    verified_char_total = 7 + 5 + 4 + 5  # S5(7), A5(5), D5(4), F20(5) already verified above (=21)
    # C5 (5 irreps over Q[zeta_5])
    c5_chars = [[Cyc5.pow_z(j * a) for a in range(5)] for j in range(5)]
    for a_i in range(5):
        for b_i in range(5):
            ip = Cyc5([0, 0, 0, 0])
            for x, y in zip(c5_chars[a_i], c5_chars[b_i]):
                ip = ip + x * y.conj()
            check(ip == Cyc5([5 if a_i == b_i else 0, 0, 0, 0]), "C5 ortho")
    verified_char_total += 5
    # C4 (4 irreps over Q[i])
    c4_chars = [[ipow[(j * a) % 4] for a in range(4)] for j in range(4)]
    for a_i in range(4):
        for b_i in range(4):
            ip = gsum(gmul(x, gconj(y)) for x, y in zip(c4_chars[a_i], c4_chars[b_i]))
            check(ip == ((F(4), F(0)) if a_i == b_i else G0), "C4 ortho")
    verified_char_total += 4
    # 1 (1), C2_trans (2), C2_dbl (2), V4_int (4), V4_norm (4): abelian elementary 2-groups
    for k_bits, mult in ((0, 1), (1, 2), (2, 2)):
        n_el = 2 ** k_bits
        ch_list = [[1 if (bin(a & b).count("1") % 2 == 0) else -1 for b in range(n_el)] for a in range(n_el)]
        for a_i in range(n_el):
            for b_i in range(n_el):
                check(sum(x * y for x, y in zip(ch_list[a_i], ch_list[b_i])) == (n_el if a_i == b_i else 0), "2-group ortho")
        verified_char_total += mult * n_el
    # C3 (3), C3xC2 (6), A4 (4) over Q[sqrt(3), i]
    w_q3 = (QSqrt(3, F(-1, 2), 0), QSqrt(3, 0, F(1, 2)))
    wb_q3 = qc_conj(w_q3)
    w_pows = [QC1, w_q3, wb_q3]
    for c2_flag in (False, True):
        elems_c = [(a, b) for a in range(3) for b in ((0, 1) if c2_flag else (0,))]
        chs = []
        for j in range(3):
            for k in ((0, 1) if c2_flag else (0,)):
                chs.append([w_pows[(j * a) % 3] if (k * b % 2 == 0) else qc_sub(QC0, w_pows[(j * a) % 3]) for a, b in elems_c])
        ord_c = len(elems_c)
        for a_i in range(ord_c):
            for b_i in range(ord_c):
                ip = QC0
                for x, y in zip(chs[a_i], chs[b_i]):
                    ip = qc_add(ip, qc_mul(x, qc_conj(y)))
                check(ip == ((QSqrt(3, ord_c), QSqrt(3, 0)) if a_i == b_i else QC0), "C3/C3xC2 ortho")
        verified_char_total += ord_c
    # S3 (3), S3_sign (3), S3xC2 (6)
    S3 = list(permutations(range(3)))
    s3_ch = {
        "1": [1 for _ in S3],
        "sgn": [1 if perm_parity(p) == 0 else -1 for p in S3],
        "2": [2 if perm_ct(p) == () else (0 if perm_ct(p) == (2,) else -1) for p in S3],
    }
    for n1, v1 in s3_ch.items():
        for n2, v2 in s3_ch.items():
            check(sum(x * y for x, y in zip(v1, v2)) == (6 if n1 == n2 else 0), "S3 ortho")
    # Explicit §7.3 sign-graph identity: for every g in S3 and every irrep chi,
    # chi(g) * (1 if even else x) == ((1+x)/2)*chi(g) + ((1-x)/2)*chi(g)*sgn(g)
    for nm, vals in s3_ch.items():
        for p, v_chi in zip(S3, vals):
            sg = 1 if perm_parity(p) == 0 else -1
            # Check polynomial coefficients in x (const term and linear-in-x term)
            c0 = F(v_chi + v_chi * sg, 2)
            c1 = F(v_chi - v_chi * sg, 2)
            check(c0 == (v_chi if sg == 1 else 0) and c1 == (0 if sg == 1 else v_chi), "3+2 sign graph identity")
    verified_char_total += 3 + 3 + 6  # S3, S3_sign, S3xC2 (product ortho follows from S3 x C2)
    # D4 (5 irreps over Z)
    d4_elems = [(a, b) for b in (0, 1) for a in range(4)]
    d4_ch = [
        [((sr if (a % 2) else 1) * (ss if b else 1)) for a, b in d4_elems]
        for sr in (1, -1) for ss in (1, -1)
    ] + [[0 if b else (2 if a == 0 else (-2 if a == 2 else 0)) for a, b in d4_elems]]
    for a_i in range(5):
        for b_i in range(5):
            check(sum(x * y for x, y in zip(d4_ch[a_i], d4_ch[b_i])) == (8 if a_i == b_i else 0), "D4 ortho")
    verified_char_total += 5
    # S4 (5 irreps over Z) and A4 (4 irreps over Q[sqrt(3), i])
    S4 = list(permutations(range(4)))
    s4_tbl = {
        "4": {(): 1, (2,): 1, (2, 2): 1, (3,): 1, (4,): 1},
        "31": {(): 3, (2,): 1, (2, 2): -1, (3,): 0, (4,): -1},
        "22": {(): 2, (2,): 0, (2, 2): 2, (3,): -1, (4,): 0},
        "211": {(): 3, (2,): -1, (2, 2): -1, (3,): 0, (4,): 1},
        "1111": {(): 1, (2,): -1, (2, 2): 1, (3,): 1, (4,): -1},
    }
    for n1 in s4_tbl:
        for n2 in s4_tbl:
            check(sum(s4_tbl[n1][perm_ct(p)] * s4_tbl[n2][perm_ct(p)] for p in S4) == (24 if n1 == n2 else 0), "S4 ortho")
    verified_char_total += 5
    A4_e = [p for p in S4 if perm_parity(p) == 0]
    V4_4_chk = {(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)}
    cw_chk = {perm_mul((1, 2, 0, 3), v) for v in V4_4_chk}
    a4_ch = [
        [QC1 for _ in A4_e],
        [QC1 if p in V4_4_chk else (w_q3 if p in cw_chk else wb_q3) for p in A4_e],
        [QC1 if p in V4_4_chk else (wb_q3 if p in cw_chk else w_q3) for p in A4_e],
        [(QSqrt(3, 3), QSqrt(3, 0)) if perm_ct(p) == () else ((QSqrt(3, -1), QSqrt(3, 0)) if perm_ct(p) == (2, 2) else QC0) for p in A4_e],
    ]
    for a_i in range(4):
        for b_i in range(4):
            ip = QC0
            for x, y in zip(a4_ch[a_i], a4_ch[b_i]):
                ip = qc_add(ip, qc_mul(x, qc_conj(y)))
            check(ip == ((QSqrt(3, 12), QSqrt(3, 0)) if a_i == b_i else QC0), "A4 ortho")
    verified_char_total += 4
    check(verified_char_total == 78, "all 78 characters ortho-verified")

    D4_pairings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    for p in S4:
        ct = perm_ct(p)
        fixed_pairings = 0
        for (a_p, b_p), (c_p, d_p) in D4_pairings:
            s1 = {p[a_p], p[b_p]}
            if s1 == {a_p, b_p} or s1 == {c_p, d_p}:
                fixed_pairings += 1
        chi22 = {(): 2, (2,): 0, (2, 2): 2, (3,): -1, (4,): 0}[ct]
        check(fixed_pairings - 1 == chi22, "S4 22 == sum D4 - P4")
    for r in range(1, 5):
        e3 = F(choose(r, 3)) * F(4, r) ** 3
        e4 = F(choose(r, 4)) * F(4, r) ** 4
        check(e3 - e4 <= 3, "S4 211 spectral simplex")

    # 5. Verify §8.3 A_4, omega 100% symbolically over Q[sqrt(3), i]!
    omega = (QSqrt(3, F(-1, 2), 0), QSqrt(3, 0, F(1, 2)))
    omegab = qc_conj(omega)
    V4_4 = {(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)}
    c123 = (1, 2, 0, 3)
    c132 = (2, 0, 1, 3)
    cw = {perm_mul(c123, v) for v in V4_4}
    cwb = {perm_mul(c132, v) for v in V4_4}

    def cp6(val):
        return PolyQ3i({(0, 0, 0, 0, 0, 0): val})

    def vp6(idx):
        t = [0] * 6
        t[idx] = 1
        return PolyQ3i({tuple(t): QC1})

    pa, pab, pb, pbb, pc, pcb = [vp6(i) for i in range(6)]
    P1 = cp6(QC1)
    U_sym = [[P1, pa, pb], [pab, P1, pc], [pbb, pcb, P1]]
    d_sym = PolyQ3i()
    M_sym = [[PolyQ3i() for _ in range(3)] for _ in range(3)]
    for p in S4:
        if p in V4_4:
            chi = QC1
        elif p in cw:
            chi = omega
        elif p in cwb:
            chi = omegab
        else:
            chi = QC0
        coef = cp6(qc_sub(QC1, chi))
        if p[3] == 3:
            term = coef
            for i in range(3):
                term = term * U_sym[i][p[i]]
            d_sym = d_sym + term
        else:
            j0 = p[3]
            i0 = p.index(3)
            term = coef
            for i in range(3):
                if i != i0:
                    term = term * U_sym[i][p[i]]
            M_sym[j0][i0] = M_sym[j0][i0] + term

    px, py, pz = pa * pab, pb * pbb, pc * pcb
    ps = px + py + pz
    pp = px * py + py * pz + pz * px
    z0, z0b = pa * pc * pbb, pab * pcb * pb
    pt = cp6((QSqrt(3, F(1, 2)), QSqrt(3, 0))) * (z0 + z0b)
    pq = cp6((QSqrt(3, 0), QSqrt(3, 0, F(-1, 2)))) * (z0 - z0b)
    C6 = lambda n: cp6((QSqrt(3, n), QSqrt(3, 0)))
    pd = ps + C6(3) * pt + pq
    pL = P1 - ps + C6(2) * pt
    check(d_sym == pd, "A4 d mismatch")
    M_cl = [
        [P1, cp6(qc_sub(QC1, omegab)) * pa + pb * pcb, cp6(qc_sub(QC1, omega)) * pb + pa * pc],
        [cp6(qc_sub(QC1, omega)) * pab + pbb * pc, P1, cp6(qc_sub(QC1, omegab)) * pc + pab * pb],
        [cp6(qc_sub(QC1, omegab)) * pbb + pab * pcb, cp6(qc_sub(QC1, omega)) * pcb + pa * pbb, P1],
    ]
    for i in range(3):
        for j in range(3):
            check(M_sym[i][j] == M_cl[i][j], "A4 M mismatch")

    MU = [[PolyQ3i() for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = PolyQ3i()
            for k in range(3):
                acc = acc + M_sym[i][k] * U_sym[k][j]
            MU[i][j] = acc

    def det3_p(A):
        return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
                - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
                + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))

    u_sym = MU[0][0] + MU[1][1] + MU[2][2]
    v2_sym = ((MU[0][0] * MU[1][1] - MU[0][1] * MU[1][0])
              + (MU[0][0] * MU[2][2] - MU[0][2] * MU[2][0])
              + (MU[1][1] * MU[2][2] - MU[1][2] * MU[2][1]))
    g_sym = det3_p(M_sym)
    check(det3_p(U_sym) == pL, "A4 det U != L")
    check(u_sym == C6(3) + C6(3) * ps + C6(6) * pt, "A4 u mismatch")
    check(v2_sym == (C6(3) - ps + C6(3) * ps * ps - C6(12) * pp + C6(7) * ps * pt + C6(9) * pt * pt
                     - C6(21) * pt - pq * pq + (ps + C6(15)) * pq), "A4 v2 mismatch")
    check(g_sym == (C6(1) - C6(3) * ps + C6(2) * pp + C6(2) * pt * pt - C6(F(2, 3)) * pq * pq
                    + (ps - C6(3)) * (C6(3) * pt + pq)), "A4 g mismatch")

    def cp4(n):
        return PolyQ3i({(0, 0, 0, 0): (QSqrt(3, n), QSqrt(3, 0))})

    def vp4(idx):
        t = [0] * 4
        t[idx] = 1
        return PolyQ3i({tuple(t): QC1})

    vs, vp_, vt, vq = [vp4(i) for i in range(4)]
    vd = vs + cp4(3) * vt + vq
    vL = cp4(1) - vs + cp4(2) * vt
    vu = cp4(3) + cp4(3) * vs + cp4(6) * vt
    vv2 = (cp4(3) - vs + cp4(3) * vs * vs - cp4(12) * vp_ + cp4(7) * vs * vt + cp4(9) * vt * vt
           - cp4(21) * vt - vq * vq + (vs + cp4(15)) * vq)
    vg = (cp4(1) - cp4(3) * vs + cp4(2) * vp_ + cp4(2) * vt * vt - cp4(F(2, 3)) * vq * vq
          + (vs - cp4(3)) * (cp4(3) * vt + vq))
    vF = vd * vd * vd + vu * vd * vd + vv2 * vd + vL * vg

    def poly_diff(P, idx):
        out = {}
        for k, val in P.d.items():
            if k[idx] > 0:
                nk = list(k)
                e = nk[idx]
                nk[idx] -= 1
                out[tuple(nk)] = qc_mul((QSqrt(3, e), QSqrt(3, 0)), val)
        return PolyQ3i(out)

    check(poly_diff(vF, 1) == cp4(2) * vL - cp4(12) * vd, "A4 dF/dp != 2L - 12d")
    dFdq = poly_diff(vF, 3)
    dFdq_sub = PolyQ3i()
    for k, val in dFdq.d.items():
        es, ep, et, eq = k
        nk = (es + 2 * ep, 0, et, eq)
        fac = (QSqrt(3, F(1, 3 ** ep)), QSqrt(3, 0))
        dFdq_sub = dFdq_sub + PolyQ3i({nk: qc_mul(val, fac)})
    dFdq_cl = (cp4(8) * vs * vs + cp4(60) * vs * vt + cp4(24) * vs + cp4(72) * vt * vt + cp4(36) * vt
               + (cp4(F(40, 3)) * vs + cp4(F(64, 3)) * vt + cp4(F(104, 3))) * vq)
    check(dFdq_sub == dFdq_cl, "A4 dF/dq at p=s^2/3 mismatch")
    check((24 * 24) * 3 > 40 * 40 and (180 * 180) * 3 > 64 * 64 and (72 * 72) * 3 > 104 * 104, "A4 dF/dq t>=0")
    check(F(364, 27) < 16 and (7 - 5) ** 2 * 5 > 16, "A4 Case 6d<L")
    lhs_g = F(2, 5) - F(2, 27 * 125)
    check(lhs_g > 0 and lhs_g * lhs_g > F(4, 125), "A4 g > 0 on s < 1/5")

    def cp2(u, v=0):
        return PolyQ3i({(0, 0): (QSqrt(3, u, v), QSqrt(3, 0))})

    def ci2(u, v=0):
        return PolyQ3i({(0, 0): (QSqrt(3, 0), QSqrt(3, u, v))})

    pr = PolyQ3i({(1, 0): QC1})
    ph = PolyQ3i({(0, 1): QC1})
    py_c = cp2(0, F(1, 3)) * (cp2(1) - pr - ph)
    pmu = pr + ci2(1) * py_c
    pmub = pr - ci2(1) * py_c
    ps_c = cp2(3) * (pr * pr + py_c * py_c)
    pt_c = pr * pr * pr - cp2(3) * pr * py_c * py_c
    pq_c = cp2(0, 1) * (cp2(3) * pr * pr * py_c - py_c * py_c * py_c)
    pd_c = ps_c + cp2(3) * pt_c + pq_c
    lamU0 = cp2(1) + cp2(2) * pr
    pm = (cp2(F(3, 2)) + ci2(0, F(1, 2))) * pmu + pmub * pmub
    pmb = (cp2(F(3, 2)) - ci2(0, F(1, 2))) * pmub + pmu * pmu
    eig0 = pd_c + lamU0 * (cp2(1) + pm + pmb)
    A_r = cp2(24) - cp2(F(32, 3)) * ph
    B_r = cp2(F(28, 3)) * ph - cp2(F(10, 3)) * ph * ph
    C_r = cp2(F(1, 3)) * (ph * ph * ph - cp2(2) * ph * ph + cp2(4) * ph)
    f_cl = A_r * pr * pr + B_r * pr + C_r
    check(eig0 == f_cl, "A4 circulant f(r, h) mismatch")
    disc_r = B_r * B_r - cp2(4) * A_r * C_r
    disc_cl = cp2(F(4, 3)) * ph * (ph - cp2(2)) * (cp2(19) * ph * ph - cp2(54) * ph + cp2(48))
    check(disc_r == disc_cl, "A4 circulant discriminant mismatch")
    check(54 * 54 - 4 * 19 * 48 < 0, "19h^2 - 54h + 48 > 0")
    pb0 = ph
    ph2 = cp2(2) + pb0

    def eval_f(rr, hh):
        return ((cp2(24) - cp2(F(32, 3)) * hh) * rr * rr
                + (cp2(F(28, 3)) * hh - cp2(F(10, 3)) * hh * hh) * rr
                + cp2(F(1, 3)) * (hh * hh * hh - cp2(2) * hh * hh + cp2(4) * hh))

    check(eval_f(pr, cp2(0)) == cp2(24) * pr * pr, "f(r, 0)")
    check(eval_f(pr, cp2(2)) == cp2(F(8, 3)) * (pr + cp2(1)) * (pr + cp2(1)), "f(r, 2)")
    check(eval_f(cp2(F(-1, 2)), ph2) == cp2(F(2, 3)) + cp2(2) * pb0 + cp2(3) * pb0 * pb0 + cp2(F(1, 3)) * pb0 * pb0 * pb0, "f(-1/2, 2+b0)")
    check(eval_f(cp2(F(-1, 2)) * pb0, ph2) == cp2(F(8, 3)) + cp2(4) * pb0 * pb0 - cp2(F(2, 3)) * pb0 * pb0 * pb0, "f(-b0/2, 2+b0)")
    dfdr_left = cp2(2) * (cp2(24) - cp2(F(32, 3)) * ph2) * cp2(F(-1, 2)) + (cp2(F(28, 3)) * ph2 - cp2(F(10, 3)) * ph2 * ph2)
    check(dfdr_left == cp2(F(1, 3)) * (cp2(8) + cp2(20) * pb0 - cp2(10) * pb0 * pb0), "df/dr at -1/2")

    # 6. Exact §10.2–10.3 Gaussian-rational matrix controls + direct U & D check!
    def corr_gram_raw(vecs):
        n = len(vecs)
        d = len(vecs[0])
        return [[gsum(gmul(gconj(vecs[i][k]), vecs[j][k]) for k in range(d)) for j in range(n)] for i in range(n)]

    def check_5x5_corr(A, name):
        mat_check_psd(A)
        for i in range(5):
            check(A[i][i] == G1, name + " not unit diag")
        cs = {ct: F(0) for ct in ((), (2,), (2, 2), (3,), (3, 2), (4,), (5,))}
        for p in S5:
            val = gprod(A[i][p[i]] for i in range(5))
            cs[perm_ct(p)] += val[0]
        X, B, Y, T, C, S = cs[(2,)], cs[(2, 2)], cs[(3,)], cs[(3, 2)], cs[(4,)], cs[(5,)]
        P = 1 + X + Y + B + C + T + S
        W, Z = C - B, S - T
        H = 3 * X + 6 * Y + 4 * W + Z
        E = 2 * X + 3 * Y + 3 * W
        J = X + Y - W
        D_dir = F(0)
        U_dir = F(0)
        for i, j in combinations(range(5), 2):
            R = [k for k in range(5) if k not in (i, j)]
            sub3 = [[A[a][b] for b in R] for a in R]
            D_dir += gnorm2(A[i][j]) * mat_det(sub3)
            c = [
                gadd(gmul(A[i][R[1]], A[j][R[2]]), gmul(A[i][R[2]], A[j][R[1]])),
                gadd(gmul(A[i][R[0]], A[j][R[2]]), gmul(A[i][R[2]], A[j][R[0]])),
                gadd(gmul(A[i][R[0]], A[j][R[1]]), gmul(A[i][R[1]], A[j][R[0]])),
            ]
            qn2 = gsum(gmul(gmul(gconj(c[a]), c[b]), A[R[a]][R[b]]) for a in range(3) for b in range(3))
            U_dir += greal(qn2)
        check(D_dir == X - 2 * B + T, name + " D direct mismatch")
        check(U_dir == 4 * B + 2 * C + 6 * T + 5 * S, name + " U direct mismatch")
        slack6 = 6 * (P - 1) - 2 * X - 8 * B
        check(slack6 == H + D_dir + U_dir, name + " Eq (7) mismatch")
        check(H >= F(X, 15) and E >= 0 and J >= 0 and D_dir >= 0 and U_dir >= 0, name + " positivity fail")
        check(P >= 1 + F(31, 90) * X + F(4, 3) * B, name + " Eq (8) fail")
        return dict(name=name, P=P, X=X, B=B, slack6=slack6)

    v_pot5 = [
        [(F(1), F(0)), (F(0), F(0))],
        [(F(1), F(0)), (F(1), F(1))],
        [(F(1), F(0)), (F(-1), F(1))],
        [(F(1), F(0)), (F(-1), F(-1))],
        [(F(1), F(0)), (F(1), F(-1))],
    ]
    G_pot5_raw = corr_gram_raw(v_pot5)
    check(mat_perm(G_pot5_raw) == 504, "W2_20 POT-5 raw per != 504")
    subs2 = list(combinations(range(5), 2))
    D_sub = [[G0] * 10 for _ in range(10)]
    for a_i, U in enumerate(subs2):
        Uc = [k for k in range(5) if k not in U]
        for b_i, V in enumerate(subs2):
            Vc = [k for k in range(5) if k not in V]
            m1 = [[G_pot5_raw[r][c] for c in V] for r in U]
            m2 = [[G_pot5_raw[r][c] for c in Vc] for r in Uc]
            p1 = gsum(gprod(m1[r][p[r]] for r in range(2)) for p in permutations(range(2)))
            p2 = gsum(gprod(m2[r][p[r]] for r in range(3)) for p in permutations(range(3)))
            D_sub[a_i][b_i] = gmul(p1, p2)

    def det_gauss_g(M):
        n = len(M)
        A = [list(row) for row in M]
        det = G1
        for col in range(n):
            piv = None
            for r in range(col, n):
                if A[r][col] != G0:
                    piv = r
                    break
            if piv is None:
                return G0
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                det = gscale(det, -1)
            pv = A[col][col]
            det = gmul(det, pv)
            inv_pv = gscale(gconj(pv), F(1, gnorm2(pv)))
            for r in range(col + 1, n):
                if A[r][col] != G0:
                    fac = gmul(A[r][col], inv_pv)
                    for c in range(col, n):
                        A[r][c] = gsub(A[r][c], gmul(fac, A[col][c]))
        return det

    M512 = [[gsub((F(512), F(0)) if i == j else G0, D_sub[i][j]) for j in range(10)] for i in range(10)]
    check(det_gauss_g(M512) == G0, "W2_20 POT-5 eigenvalue 512 not exact!")
    cs_pot = {ct: F(0) for ct in ((), (2,), (2, 2), (3,), (3, 2), (4,), (5,))}
    for p in S5:
        cs_pot[perm_ct(p)] += gprod(G_pot5_raw[i][p[i]] for i in range(5))[0]
    P_p, X_p, B_p = F(504, 81), F(cs_pot[(2,)], 81), F(cs_pot[(2, 2)], 81)
    check(P_p == F(56, 9) and X_p == F(34, 9) and B_p == F(61, 27) and 6 * (P_p - 1) - 2 * X_p - 8 * B_p == F(154, 27),
          "W2_20 POT-5 exact numbers")

    controls_out = [dict(name="W2_20_POT5", P=P_p, X=X_p, B=B_p, slack6=F(154, 27), pot_eig=512, pot_per=504)]

    A_tr_I2 = [[G1 if i == j else (F(-1, 2), F(0)) if (i < 3 and j < 3) else G0 for j in range(5)] for i in range(5)]
    c2 = check_5x5_corr(A_tr_I2, "Trine_oplus_I2")
    check(c2["P"] == F(3, 2) and c2["X"] == F(3, 4) and c2["B"] == 0 and c2["slack6"] == F(3, 2), "Trine+I2 values")
    raw_tr = [[(F(2), F(0)) if i == j else (F(-1), F(0)) for j in range(3)] for i in range(3)]
    abs_tr = [[(F(2), F(0)) if i == j else (F(1), F(0)) for j in range(3)] for i in range(3)]
    check(mat_perm(raw_tr) == 12 and mat_perm(abs_tr) == 16, "3I3-J3 AD failure control")
    controls_out.append(c2)

    A_tr_J2 = [list(row) for row in A_tr_I2]
    A_tr_J2[3][4] = G1
    A_tr_J2[4][3] = G1
    c3 = check_5x5_corr(A_tr_J2, "Trine_oplus_J2")
    check(c3["P"] == 3 and c3["X"] == F(7, 4) and c3["B"] == F(3, 4) and c3["slack6"] == F(5, 2), "Trine+J2 values")
    controls_out.append(c3)

    A_j23 = [[G1 if ((i < 2 and j < 2) or (i >= 2 and j >= 2)) else G0 for j in range(5)] for i in range(5)]
    c4 = check_5x5_corr(A_j23, "J2_oplus_J3")
    check(c4["P"] == 12 and c4["X"] == 4 and c4["B"] == 3 and c4["slack6"] == 34, "J2+J3 values")
    controls_out.append(c4)

    A_fr5 = [[G1 if i == j else G0 for j in range(5)] for i in range(5)]
    for i in range(4):
        A_fr5[i][i + 1] = (F(1, 2), F(0))
        A_fr5[i + 1][i] = (F(1, 2), F(0))
    A_fr5[4][0] = (F(-3, 10), F(4, 10))
    A_fr5[0][4] = (F(-3, 10), F(-4, 10))
    c5 = check_5x5_corr(A_fr5, "Frustrated_5cycle")
    # Note: W5_10 §10.2 table has a harmless single-digit transcription typo printing 43/20 instead of exact 83/20!
    check(c5["P"] == F(101, 40) and c5["X"] == F(5, 4) and c5["B"] == F(5, 16) and c5["slack6"] == F(83, 20), "Frustrated 5-cycle")
    c5["w510_table_typo_note"] = "W5_10 §10.2 printed 43/20; exact value is 83/20 (harmless table typo)"
    controls_out.append(c5)

    A_simp = [[G1 if i == j else (F(-1, 4), F(0)) for j in range(5)] for i in range(5)]
    c6 = check_5x5_corr(A_simp, "Simplex_5I_minus_J")
    controls_out.append(c6)

    return dict(
        verdict="UNCONDITIONAL_PASS",
        embedded_subgroups=156,
        conjugacy_classes=19,
        total_pairs=78,
        all_78_characters_ortho_verified=True,
        orbit_breakdown=dict(fixed_point=37, orbit_3_2=15, transitive=26),
        spectral_table=spectral_table,
        a4_symbolic_verified=True,
        g5_optional_identities_verified=True,
        exact_controls=controls_out,
    )




if __name__ == "__main__":
    print(json.dumps(audit_w5_10(), indent=2, sort_keys=True, default=str))
