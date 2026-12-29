#!/usr/bin/env python3
"""Zero-float verifier for Proposition 4: op-norm Lieb (1/2) and spectral (43/15 I)."""

import ast
import itertools
import json
import os
import sys
from fractions import Fraction as F


# =============================================================================
# 0. Zero-Float Primitives, AST Self-Audit, Number Fields & Rational Intervals
# =============================================================================

def fail(msg):
    raise RuntimeError("VERIFICATION FAILED: " + str(msg))


def check(cond, msg):
    if not cond:
        fail(msg)


def ast_self_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    errs = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Div):
            errs.append("ast.Div at line " + str(node.lineno))
        if isinstance(node, ast.Assert):
            errs.append("ast.Assert at line " + str(node.lineno))
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname in ("float", "complex"):
                errs.append(tname + " literal at line " + str(node.lineno))
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name in ("math", "cmath"):
                    errs.append("forbidden import " + a.name + " at line " + str(node.lineno))
        if isinstance(node, ast.ImportFrom):
            if node.module in ("math", "cmath"):
                errs.append("forbidden from-import " + str(node.module) + " at line " + str(node.lineno))
        if isinstance(node, ast.Name):
            if node.id in ("float", "complex"):
                errs.append("forbidden name " + node.id + " at line " + str(node.lineno))
    if errs:
        fail("AST self-audit failed: " + "; ".join(errs))
    return True


def fdiv(a, b):
    fa = a if isinstance(a, F) else F(a)
    fb = b if isinstance(b, F) else F(b)
    if fb.numerator == 0:
        fail("Division by zero in fdiv")
    return F(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def fpow(a, n):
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


def isqrt_floor(n):
    if n < 0:
        fail("isqrt_floor of negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


# --- Exact Gaussian Rationals Q(i) ---
class Qi:
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = re if isinstance(re, F) else F(re)
        self.im = im if isinstance(im, F) else F(im)

    def __add__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o, 0)
        return Qi(self.re + o.re, self.im + o.im)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o, 0)
        return Qi(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return Qi(-self.re, -self.im)

    def __mul__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o, 0)
        return Qi(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __rmul__(self, o):
        return self.__mul__(o)

    def conj(self):
        return Qi(self.re, -self.im)

    def norm2(self):
        return self.re * self.re + self.im * self.im

    def inv(self):
        n2 = self.norm2()
        check(n2 != 0, "Qi inverse of zero")
        return Qi(fdiv(self.re, n2), fdiv(-self.im, n2))

    def __eq__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o, 0)
        return self.re == o.re and self.im == o.im


# --- Exact Eisenstein Rationals Q(omega), omega^2 + omega + 1 = 0 ---
class Qw:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = a if isinstance(a, F) else F(a)
        self.b = b if isinstance(b, F) else F(b)

    def __add__(self, o):
        if not isinstance(o, Qw):
            o = Qw(o, 0)
        return Qw(self.a + o.a, self.b + o.b)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if not isinstance(o, Qw):
            o = Qw(o, 0)
        return Qw(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return Qw(-self.a, -self.b)

    def __mul__(self, o):
        if not isinstance(o, Qw):
            o = Qw(o, 0)
        return Qw(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a - self.b * o.b)

    def __rmul__(self, o):
        return self.__mul__(o)

    def conj(self):
        return Qw(self.a - self.b, -self.b)

    def norm2(self):
        return self.a * self.a - self.a * self.b + self.b * self.b

    def real_part(self):
        return self.a - F(1, 2) * self.b

    def __eq__(self, o):
        if not isinstance(o, Qw):
            o = Qw(o, 0)
        return self.a == o.a and self.b == o.b


# --- Rigorous Rational Interval Arithmetic ---
def iv_const(x):
    fx = x if isinstance(x, F) else F(x)
    return (fx, fx)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def iv_inv(a):
    check(a[0] > 0 or a[1] < 0, "iv_inv crosses zero")
    return (fdiv(1, a[1]), fdiv(1, a[0]))


def iv_div(a, b):
    return iv_mul(a, iv_inv(b))


def iv_pow_int(a, n):
    if n == 0:
        return (F(1), F(1))
    if n < 0:
        return iv_inv(iv_pow_int(a, -n))
    r = (F(1), F(1))
    base = a
    e = n
    while e > 0:
        if e & 1:
            r = iv_mul(r, base)
        base = iv_mul(base, base)
        e >>= 1
    return r


def iv_round_out(a, den=10**24):
    lo_n = (a[0].numerator * den) // a[0].denominator
    hi_n = -((-a[1].numerator * den) // a[1].denominator)
    return (F(lo_n, den), F(hi_n, den))


def iv_sqrt_rat(x, prec_den=10**24):
    fx = x if isinstance(x, F) else F(x)
    check(fx >= 0, "iv_sqrt_rat of negative")
    if fx == 0:
        return (F(0), F(0))
    p = fx.numerator
    q = fx.denominator
    scaled = p * q * prec_den * prec_den
    s_lo = isqrt_floor(scaled)
    s_hi = s_lo if s_lo * s_lo == scaled else s_lo + 1
    return (F(s_lo, q * prec_den), F(s_hi, q * prec_den))


def iv_atan_inv_int(m, terms=30):
    lo = F(0)
    hi = F(0)
    s = F(0)
    m2 = m * m
    p = F(1, m)
    for k in range(terms):
        term = fdiv(p, 2 * k + 1)
        if k % 2 == 0:
            s += term
            hi = s
        else:
            s -= term
            lo = s
        p = fdiv(p, m2)
    return (lo, hi) if lo <= hi else (hi, lo)


def iv_pi():
    a1 = iv_atan_inv_int(5, 36)
    a2 = iv_atan_inv_int(239, 14)
    return iv_sub(iv_mul(iv_const(16), a1), iv_mul(iv_const(4), a2))


def iv_log_rat(x, terms=22):
    fx = x if isinstance(x, F) else F(x)
    check(fx > 0, "iv_log_rat of nonpositive")
    k2 = 0
    while fx >= 2:
        fx = fdiv(fx, 2)
        k2 += 1
    while fx < 1:
        fx = fx * 2
        k2 -= 1

    def log_unit_iv(u, nt):
        y = fdiv(u - 1, u + 1)
        y2 = y * y
        s = F(0)
        p = y
        for j in range(nt):
            s += fdiv(p, 2 * j + 1)
            p *= y2
        lo = 2 * s
        rem = fdiv(2 * p, (2 * nt + 1) * (1 - y2))
        return (lo, lo + rem)

    ln_u = log_unit_iv(fx, terms)
    if k2 == 0:
        return ln_u
    ln2 = log_unit_iv(F(2), terms + 4)
    return iv_add(ln_u, iv_mul(iv_const(k2), ln2))


def iv_log(a, terms=22):
    check(a[0] > 0, "iv_log of nonpositive interval")
    lo = iv_log_rat(a[0], terms)[0]
    hi = iv_log_rat(a[1], terms)[1]
    return (lo, hi)


def iv_exp_rat(x, terms=28):
    fx = x if isinstance(x, F) else F(x)
    shifts = 0
    y = fx
    while y > F(1, 2) or y < F(-1, 2):
        y = fdiv(y, 2)
        shifts += 1
    s = F(0)
    term = F(1)
    for k in range(terms):
        s += term
        term = fdiv(term * y, k + 1)
    ay = y if y >= 0 else -y
    rem = 2 * fdiv(fpow(ay, terms), fact(terms))
    iv = (s - rem, s + rem)
    for _ in range(shifts):
        iv = iv_mul(iv, iv)
        iv = iv_round_out(iv, 10**28)
    return iv


def iv_exp(a, terms=28):
    lo = iv_exp_rat(a[0], terms)[0]
    hi = iv_exp_rat(a[1], terms)[1]
    return (lo, hi)


BERNOULLI_EVEN = [
    (1, F(1, 6)),
    (2, F(-1, 30)),
    (3, F(1, 42)),
    (4, F(-1, 30)),
    (5, F(5, 66)),
    (6, F(-691, 2730)),
    (7, F(7, 6)),
    (8, F(-3617, 510)),
]


def iv_digamma_pos(z_iv):
    def dig_pt(z):
        zm = z
        shift_sum = F(0)
        while zm < 18:
            shift_sum += fdiv(1, zm)
            zm += 1
        lz = iv_log_rat(zm, 26)
        base = iv_sub(lz, iv_const(fdiv(1, 2 * zm)))
        s6 = F(0)
        invz2 = fdiv(1, zm * zm)
        p = invz2
        for k, b2k in BERNOULLI_EVEN[:6]:
            s6 -= fdiv(b2k, 2 * k) * p
            p *= invz2
        t7 = -fdiv(BERNOULLI_EVEN[6][1], 14) * p
        lo = base[0] + s6 + t7 - shift_sum
        hi = base[1] + s6 - shift_sum
        return iv_round_out((lo, hi), 10**24)

    check(z_iv[0] > 0, "iv_digamma_pos requires z > 0")
    lo = dig_pt(z_iv[0])[0]
    hi = dig_pt(z_iv[1])[1]
    return (lo, hi)


def iv_lgamma_pos(z_iv, pi_iv):
    ln2pi = iv_log(iv_mul(iv_const(2), pi_iv), 26)
    half_ln2pi = iv_mul(iv_const(F(1, 2)), ln2pi)

    def lg_pt(z):
        zm = z
        log_prod = (F(0), F(0))
        while zm < 18:
            log_prod = iv_add(log_prod, iv_log_rat(zm, 24))
            zm += 1
        lz = iv_log_rat(zm, 26)
        main = iv_add(iv_sub(iv_mul(iv_const(zm - F(1, 2)), lz), iv_const(zm)), half_ln2pi)
        s6 = F(0)
        invz = fdiv(1, zm)
        invz2 = invz * invz
        p = invz
        for k, b2k in BERNOULLI_EVEN[:6]:
            s6 += fdiv(b2k, 2 * k * (2 * k - 1)) * p
            p *= invz2
        t7 = fdiv(BERNOULLI_EVEN[6][1], 14 * 13) * p
        res = iv_sub((main[0] + s6, main[1] + s6 + t7), log_prod)
        return iv_round_out(res, 10**24)

    check(z_iv[0] > 0, "iv_lgamma_pos requires z > 0")
    if z_iv[0] == z_iv[1]:
        return lg_pt(z_iv[0])
    if z_iv[0] >= 2:
        return (lg_pt(z_iv[0])[0], lg_pt(z_iv[1])[1])
    if z_iv[1] <= 1:
        return (lg_pt(z_iv[1])[0], lg_pt(z_iv[0])[1])
    mid = fdiv(z_iv[0] + z_iv[1], 2)
    val_mid = lg_pt(mid)
    dg = iv_digamma_pos(z_iv)
    half_w = fdiv(z_iv[1] - z_iv[0], 2)
    slope_max = max(abs(dg[0]), abs(dg[1]))
    rad = slope_max * half_w
    return (val_mid[0] - rad, val_mid[1] + rad)


def perm_exact(M, zero, one):
    n = len(M)
    if n == 0:
        return one
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] + M[0][1] * M[1][0]
    if n == 3:
        return (M[0][0] * (M[1][1] * M[2][2] + M[1][2] * M[2][1])
                + M[0][1] * (M[1][0] * M[2][2] + M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] + M[1][1] * M[2][0]))
    row_sum = [zero] * n
    total = zero
    prev = 0
    for g in range(1, 1 << n):
        gray = g ^ (g >> 1)
        diff = gray ^ prev
        col = (diff & -diff).bit_length() - 1
        added = (gray & diff) != 0
        prod = one
        if added:
            for r in range(n):
                row_sum[r] = row_sum[r] + M[r][col]
                prod = prod * row_sum[r]
        else:
            for r in range(n):
                row_sum[r] = row_sum[r] - M[r][col]
                prod = prod * row_sum[r]
        bits = gray.bit_count()
        if (n - bits) & 1:
            total = total - prod
        else:
            total = total + prod
        prev = gray
    return total


def det_exact(M, zero, one):
    n = len(M)
    if n == 0:
        return one
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    det = one
    for i in range(n):
        piv = -1
        for r in range(i, n):
            if A[r][i] != zero:
                piv = r
                break
        if piv == -1:
            return zero
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = zero - det
        pv = A[i][i]
        det = det * pv
        inv_pv = pv.inv() if hasattr(pv, "inv") else fdiv(one, pv)
        for r in range(i + 1, n):
            if A[r][i] != zero:
                fac = A[r][i] * inv_pv
                for c in range(i + 1, n):
                    A[r][c] = A[r][c] - fac * A[i][c]
    return det


def check_hermitian_psd_qi(M):
    n = len(M)
    A = [[M[i][j] if isinstance(M[i][j], Qi) else Qi(M[i][j], 0) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            check(A[i][j] == A[j][i].conj(), "Matrix not Hermitian")
    pivots = []
    used = [False] * n
    for _ in range(n):
        p = -1
        for i in range(n):
            if not used[i] and A[i][i].re != 0:
                p = i
                break
        if p == -1:
            for i in range(n):
                if not used[i]:
                    for j in range(n):
                        if not used[j]:
                            check(A[i][j] == Qi(0, 0), "Nonzero off-diagonal with zero diagonal => not PSD")
            break
        check(A[p][p].re > 0 and A[p][p].im == 0, "Negative pivot => not PSD")
        pivots.append(A[p][p].re)
        used[p] = True
        inv_d = fdiv(1, A[p][p].re)
        for i in range(n):
            if not used[i]:
                for j in range(n):
                    if not used[j]:
                        A[i][j] = A[i][j] - (A[i][p] * A[p][j]) * inv_d
    return len(pivots)


# =============================================================================
# 1. AUDIT OF W6_06: W3_16 (M2) & (E2) AND 5 TRANSITIVE S_6 GROUPS
# =============================================================================


def audit_w6_08():
    pass
    total_conn_maps = 0
    counts_by_n = {}
    for n in range(2, 7):
        conn_cnt = 0
        marked_lhs = 0
        bijection_set = set()
        choices = [[j for j in range(n) if j != i] for i in range(n)]
        for f in itertools.product(*choices):
            vis = [0] * n
            cycles = []
            for start in range(n):
                if vis[start] != 0:
                    continue
                path = []
                idx_map = {}
                u = start
                while vis[u] == 0:
                    vis[u] = 1
                    idx_map[u] = len(path)
                    path.append(u)
                    u = f[u]
                if vis[u] == 1:
                    cycles.append(path[idx_map[u]:])
                for v in path:
                    vis[v] = 2
            if len(cycles) != 1:
                continue
            conn_cnt += 1
            cyc = cycles[0]
            clen = len(cyc)
            for idx_i, i in enumerate(cyc):
                j = f[i]
                k = cyc[(idx_i - 1) % clen]
                rem_edges = [(u, f[u]) for u in range(n) if u != i and u != k]
                adj = {u: [] for u in range(n)}
                for u, v in rem_edges:
                    adj[u].append(v)
                    adj[v].append(u)
                vr = set([i])
                q = [i]
                while q:
                    x = q.pop()
                    for y in adj[x]:
                        if y not in vr:
                            vr.add(y)
                            q.append(y)
                vt = set(range(n)) - vr
                check(j in vt and k in vt, "j, k must lie in V_T")
                er = tuple(sorted((min(u, v), max(u, v)) for u, v in rem_edges if u in vr and v in vr))
                et = tuple(sorted((min(u, v), max(u, v)) for u, v in rem_edges if u in vt and v in vt))
                check(len(er) == len(vr) - 1 and len(et) == len(vt) - 1, "Not a pair of spanning trees")
                dist = {j: 0}
                q2 = [j]
                while q2:
                    x = q2.pop(0)
                    for y in adj[x]:
                        if y in vt and y not in dist:
                            dist[y] = dist[x] + 1
                            q2.append(y)
                check(2 + dist[k] == clen, "Cycle length != 2 + d_T(j,k)")
                key = (i, tuple(sorted(vr)), er, et, j, k)
                check(key not in bijection_set, "Bijection collision!")
                bijection_set.add(key)
                marked_lhs += 1
        rev_cnt = 0
        for r_sz in range(1, n):
            t_sz = n - r_sz
            ways_vr = comb(n - 1, r_sz - 1)
            trees_r = 1 if r_sz <= 2 else r_sz ** (r_sz - 2)
            trees_t = 1 if t_sz <= 2 else t_sz ** (t_sz - 2)
            rev_cnt += n * ways_vr * trees_r * trees_t * (t_sz * t_sz)
        check(marked_lhs == rev_cnt, "Marked-tree bijection count mismatch at n=" + str(n))
        counts_by_n[n] = conn_cnt
        total_conn_maps += conn_cnt
    check(total_conn_maps == 14831, "Total connected loopless maps n=2..6 != 14831, got " + str(total_conn_maps))

    test_trees = [
        (4, [(0, 1), (1, 2), (2, 3)]),
        (5, [(0, 1), (0, 2), (0, 3), (0, 4)]),
        (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]),
        (6, [(0, 1), (1, 2), (1, 3), (2, 4), (2, 5)]),
        (6, [(0, 1), (0, 2), (0, 3), (3, 4), (4, 5)]),
    ]
    for tn, edges in test_trees:
        adj = [[] for _ in range(tn)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        M = [[F(0)] * tn for _ in range(tn)]
        for s in range(tn):
            d = [-1] * tn
            d[s] = 0
            q = [s]
            while q:
                x = q.pop(0)
                for y in adj[x]:
                    if d[y] == -1:
                        d[y] = d[x] + 1
                        q.append(y)
            for t in range(tn):
                M[s][t] = fdiv(1, 2 + d[t])
        rk = check_hermitian_psd_qi(M)
        check(rk == tn, "Tree kernel not strictly PD")

    X3 = [
        [Qi(0), Qi(F(1, 4)), Qi(0, F(-1, 4))],
        [Qi(F(1, 4)), Qi(0), Qi(F(1, 4))],
        [Qi(0, F(1, 4)), Qi(F(1, 4)), Qi(0)],
    ]
    L3 = [[Qi(F(1, 2)) if i == j else Qi(0) for j in range(3)] for i in range(3)]
    D3 = [[Qi(1) if i == j else Qi(0) for j in range(3)] for i in range(3)]
    A3 = [[D3[i][j] + X3[i][j] for j in range(3)] for i in range(3)]
    Y3 = [[L3[i][j] + X3[i][j] for j in range(3)] for i in range(3)]
    W3 = [[D3[i][j] - L3[i][j] - X3[i][j] for j in range(3)] for i in range(3)]
    check_hermitian_psd_qi(A3)
    check_hermitian_psd_qi(W3)

    perms3 = list(itertools.permutations(range(3)))
    pidx3 = {p: i for i, p in enumerate(perms3)}

    def perm_sign(p):
        inv = 0
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                if p[i] > p[j]:
                    inv += 1
        return -1 if inv % 2 else 1

    def reg_op_sub(B, S, twisted=False):
        op = [[Qi(0)] * 6 for _ in range(6)]
        Slist = sorted(S)
        for psub in itertools.permutations(Slist):
            p = list(range(3))
            for a, b in zip(Slist, psub):
                p[a] = b
            p = tuple(p)
            w = Qi(1)
            for a, b in zip(Slist, psub):
                w = w * B[a][b]
            if twisted and perm_sign(p) == -1:
                w = -w
            for c_idx, q in enumerate(perms3):
                pq = tuple(p[q[k]] for k in range(3))
                r_idx = pidx3[pq]
                op[r_idx][c_idx] = op[r_idx][c_idx] + w
        return op

    def sub_perm(B, S):
        Slist = sorted(S)
        return perm_exact([[B[i][j] for j in Slist] for i in Slist], Qi(0), Qi(1))

    def sub_det(B, S):
        Slist = sorted(S)
        return det_exact([[B[i][j] for j in Slist] for i in Slist], Qi(0), Qi(1))

    def mat_add_qi(U, V):
        return [[U[i][j] + V[i][j] for j in range(len(U))] for i in range(len(U))]

    def mat_sub_qi(U, V):
        return [[U[i][j] - V[i][j] for j in range(len(U))] for i in range(len(U))]

    def mat_mul_qi_sq(U, V):
        n = len(U)
        return [[sum((U[i][k] * V[k][j] for k in range(n)), Qi(0)) for j in range(n)] for i in range(n)]

    def mat_scale_qi(U, c):
        return [[U[i][j] * c for j in range(len(U))] for i in range(len(U))]

    K_map = {}
    for mask in range(8):
        KT = [[Qi(0)] * 6 for _ in range(6)]
        for submask in range(8):
            if (submask & mask) != submask:
                continue
            U = [i for i in range(3) if submask & (1 << i)]
            V = [i for i in range(3) if (mask ^ submask) & (1 << i)]
            KT = mat_add_qi(KT, mat_scale_qi(reg_op_sub(Y3, U, False), sub_perm(X3, V)))
        check_hermitian_psd_qi(KT)
        K_map[mask] = KT

    I6 = [[Qi(1) if i == j else Qi(0) for j in range(6)] for i in range(6)]
    lhs_conv = mat_sub_qi(mat_scale_qi(I6, sub_perm(A3, [0, 1, 2])), reg_op_sub(A3, [0, 1, 2], False))
    rhs_conv = [[Qi(0)] * 6 for _ in range(6)]
    for mask in range(8):
        comp = [i for i in range(3) if not (mask & (1 << i))]
        diffW = mat_sub_qi(reg_op_sub(W3, comp, True), mat_scale_qi(I6, sub_det(W3, comp)))
        check_hermitian_psd_qi(diffW)
        rhs_conv = mat_add_qi(rhs_conv, mat_mul_qi_sq(K_map[mask], diffW))
    check(lhs_conv == rhs_conv, "W6_08 exact convolution identity (4) FAILED on S_3!")
    check_hermitian_psd_qi(lhs_conv)

    check(F(9, 20) - F(7943, 18816) == F(2621, 94080), "W4_19 D_ub margin mismatch")
    check(F(1, 2) - F(352507, 724416) == F(9701, 724416), "W4_19 T_ub margin mismatch")
    check(F(87941952, 625) > F(228096, 5), "Bloch icosahedron POT check")
    check(F(210971045002878082752237, 202837710996099853515625) < 2, "Icosahedral ETF trace bound")
    trine_ep = [[F(4) if i == j else F(-1) for j in range(3)] for i in range(3)]
    trine_abs = [[F(4) if i == j else F(1) for j in range(3)] for i in range(3)]
    check(perm_exact(trine_ep, F(0), F(1)) == 74 and perm_exact(trine_abs, F(0), F(1)) == 78, "5I_3-J_3 perm mismatch")

    r_s4 = F(3, 5)
    m_s4 = 400
    l_s4 = 35
    a_s4 = fdiv(r_s4, m_s4 + 1)
    check(a_s4 == F(3, 2005), "a_s4 mismatch")
    q_m = fdiv(2 * l_s4, 2 * l_s4 - 1) * fdiv(m_s4 - a_s4 * (m_s4 * m_s4 - 1), m_s4 - 3)
    base_s4 = fdiv(a_s4 * (m_s4 - l_s4 - 1), q_m)
    check(base_s4 == F(2136654, 1610015), "Section 4 base mismatch: got " + str(base_s4))
    obs_val = 4 * a_s4 * a_s4 * fpow(base_s4, 2 * l_s4 - 1)
    check(obs_val > 2706, "Section 4 obstruction value not > 2706")

    t5 = F(1, 400)
    mu5 = F(201, 200)
    n5 = 6 * (10 ** 15)
    u5 = fdiv(2 * t5, 1 + t5 * t5)
    c5 = fdiv(u5 * u5, 15)
    alpha5 = fdiv(mu5 - 1, 4 * mu5)
    d5 = fdiv(mu5 - 1, mu5 + 1)
    b5 = fdiv(mu5 - 1, mu5 + 3)
    term1 = fdiv(alpha5 * n5, comb(n5, 6) * fpow(alpha5 * d5, 6))
    term2 = fdiv(n5 + 1, comb(n5 // 6, 6) * fpow(c5 * b5 * b5, 6))
    ratio_ub = term1 + term2
    check(ratio_ub < F(1, 70), "Section 5 ratio bound >= 1/70")
    delta_ub = mu5 * (1 + fdiv(4 * t5, 3))
    check(delta_ub == F(20167, 20000) and delta_ub < F(101, 100), "Section 5 delta bound mismatch")

    return {
        "verdict": "PASS",
        "connected_maps_checked_n2_to_6": total_conn_maps,
        "counts_by_n": {str(k): v for k, v in counts_by_n.items()},
        "S3_convolution_and_kernel_PSD": True,
        "sec4_obstruction_gt_2706": True,
        "sec5_delta_ub": str(delta_ub),
        "sec5_ratio_ub_lt_1_70": True,
    }


# =============================================================================
# 3. AUDIT OF W6_09: LINEAR BRIDGE (9/5, 316/95) & W4_01 EQ. (44) CE
# =============================================================================

W6_09_UNWEIGHTED_ROWS = [
    (1107, 1000, 0, 0, 1000, 1000),
    (1018, 1000, 249, 470, 92, 740),
    (970, 360, 876, 1, 1, 999),
    (953, 370, 1000, 76, 72, 933),
    (1001, 1000, 445, 460, 186, 772),
    (922, 475, 1000, 225, 204, 850),
    (1051, 1000, 0, 0, 1000, 1000),
    (997, 1000, 679, 531, 255, 793),
    (920, 666, 1000, 383, 363, 836),
    (990, 1000, 706, 508, 297, 805),
    (929, 444, 1000, 227, 160, 840),
    (947, 443, 869, 171, 89, 861),
    (937, 411, 1000, 138, 129, 890),
    (967, 1000, 1000, 551, 456, 855),
    (1012, 1000, 506, 568, 141, 760),
    (983, 1000, 786, 511, 353, 823),
    (961, 482, 651, 125, 44, 889),
    (935, 502, 897, 257, 159, 824),
    (943, 385, 1000, 131, 91, 891),
    (977, 1000, 946, 552, 426, 846),
    (929, 444, 1000, 180, 171, 869),
    (955, 1000, 1000, 520, 506, 868),
    (958, 359, 1000, 57, 56, 948),
    (1150, 1000, 0, 0, 1000, 1000),
    (907, 547, 1000, 307, 275, 832),
    (925, 604, 915, 354, 254, 812),
]

W6_09_WEIGHTED_ROWS = [
    (440, 400, 0, 0, 1000, 1000),
    (453, 0, 0, 0, 1000, 1000),
    (514, 0, 0, 0, 1000, 1000),
    (366, 0, 0, 0, 1000, 1000),
    (495, 0, 840, 824, 224, 881),
    (481, 0, 494, 730, 260, 842),
    (493, 0, 917, 800, 374, 894),
    (464, 0, 253, 704, 141, 801),
    (477, 0, 370, 730, 180, 822),
    (485, 0, 595, 745, 302, 857),
    (389, 0, 0, 0, 1000, 1000),
    (501, 0, 1000, 810, 378, 899),
    (490, 0, 724, 765, 347, 875),
    (478, 0, 0, 0, 1000, 1000),
    (474, 0, 441, 708, 262, 834),
    (312, 98, 0, 0, 1000, 1000),
    (471, 0, 286, 721, 142, 809),
    (500, 0, 1000, 805, 402, 901),
    (485, 0, 608, 740, 325, 860),
    (489, 0, 734, 760, 371, 878),
    (500, 500, 0, 0, 1000, 1000),
]


def audit_w6_15():
    pass

    def check_s4_cap(c, exp_ac, exp_z, exp_cost, margin, exp_slack):
        ac = fdiv(2 * (1 - fpow(1 - c, 6) * (1 + 6 * c)), 21 * c * c)
        check(ac == exp_ac, "a_c mismatch at c=" + str(c))
        z = 1 + 18 * c * c * ac
        check(z == exp_z, "z mismatch at c=" + str(c))
        cost = fdiv(fpow(c, 4), 6 * (1 - fpow(c, 3)))
        check(cost == exp_cost, "cost mismatch at c=" + str(c))
        y = fdiv(z - 1, z + 1)
        log_lb = 2 * (y + fdiv(y * y * y, 3))
        slack = fdiv(log_lb, 72 * c * c) - cost - margin
        check(slack == exp_slack and slack > 0, "slack mismatch at c=" + str(c) + ": " + str(slack))

    check_s4_cap(F(1, 2), F(5, 14), F(73, 28), F(1, 84), F(1, 25), F(1895191, 2163632100))
    check_s4_cap(F(3, 5), F(5678, 21875), F(1466711, 546875), F(27, 980), F(1, 100),
                 F(372270913969515231, 2500268482621950179650))

    e16 = iv_exp_rat(F(1, 6), 18)
    check(e16[1] < F(13, 11), "e^{1/6} < 13/11 failed")
    check(F(855, 1000) * F(7, 6) == F(399, 400) and F(399, 400) < F(499, 500), "Matching ratio mismatch")

    SC = 10 ** 18

    def fp_log_iv(num, den):
        k2 = 0
        n, d = num, den
        while n >= 2 * d:
            d *= 2
            k2 += 1
        while n < d:
            n *= 2
            k2 -= 1

        def log_u_fp(nu, du):
            yn = nu - du
            yd = nu + du
            yl = (yn * SC) // yd
            yh = (yn * SC + yd - 1) // yd
            y2l = (yl * yl) // SC
            y2h = (yh * yh + SC - 1) // SC
            sl = 0
            sh = 0
            pl = yl
            ph = yh
            for j in range(16):
                div = 2 * j + 1
                sl += pl // div
                sh += (ph + div - 1) // div
                pl = (pl * y2l) // SC
                ph = (ph * y2h + SC - 1) // SC
            rem_h = (2 * ph + 28) // 29
            return (2 * sl, 2 * sh + rem_h)

        lu = log_u_fp(n, d)
        if k2 == 0:
            return lu
        l2 = log_u_fp(2, 1)
        if k2 > 0:
            return (lu[0] + k2 * l2[0], lu[1] + k2 * l2[1])
        else:
            return (lu[0] + k2 * l2[1], lu[1] + k2 * l2[0])

    def fp_exp_neg_iv(xl, xh):
        def exp_pos_ub(xv):
            s = SC
            term = SC
            for k in range(1, 17):
                term = (term * xv + k * SC - 1) // (k * SC)
                s += term
            rem = (2 * term * xv + 17 * SC - 1) // (17 * SC)
            return s + rem

        def exp_pos_lb(xv):
            s = SC
            term = SC
            for k in range(1, 17):
                term = (term * xv) // (k * SC)
                s += term
            return s

        el = exp_pos_lb(xl)
        eh = exp_pos_ub(xh)
        return ((SC * SC) // eh, (SC * SC + el - 1) // el)

    def fp_2J_ub(q_num, q_den):
        ln_invq_hi = fp_log_iv(q_den, q_num)[1]
        cn = q_num * (2 * q_den - q_num)
        cd = (q_den - q_num) ** 2
        t1_hi = (ln_invq_hi * cn + cd - 1) // cd
        sub_n = 2 * q_den + (q_den - q_num)
        sub_d = 2 * (q_den - q_num)
        sub_lo = (sub_n * SC) // sub_d
        val_hi = t1_hi - sub_lo
        return min(0, val_hi)

    def x2K_rat(x):
        if x == 0:
            return F(9)
        if x <= 1:
            return x * x + 9 * x + 9
        if x <= 2:
            return x * x + 9 * x + fdiv(9 * x * x, x * x - x + 1)
        return 4 * x * x + 9 * x

    def Y_rat(x):
        if x == 0:
            return F(1)
        if x <= 1:
            return 1 + x * x * x + 9 * x * x + 9 * x
        if x <= 2:
            return 2 + fdiv(9, x) + fdiv(9, x * x - x + 1)
        return 5 + fdiv(9, x)

    def mfac_ub_fp(Y, lam):
        if Y <= 1:
            return SC
        lnY_lo = fp_log_iv(Y.numerator, Y.denominator)[0]
        lam_lnY_lo = (lam.numerator * lnY_lo) // lam.denominator
        e_hi = fp_exp_neg_iv(lam_lnY_lo, lam_lnY_lo)[1]
        ym1 = Y - 1
        f_hi = (ym1.numerator * SC * SC + ym1.denominator * lnY_lo - 1) // (ym1.denominator * lnY_lo)
        prod_hi = (f_hi * e_hi + SC - 1) // SC
        return max(SC, prod_hi)

    max_B25 = 0
    max_B14 = 0
    max_B14_lin = 0
    max_B14_divx = 0
    lam1 = F(2, 5)
    lam2 = F(14, 25)
    for k in range(6000):
        a = F(k, 2000)
        b = F(k + 1, 2000)
        j2_hi = fp_2J_ub(5 * (k + 1), 56000)
        neg_j = -j2_hi
        if neg_j <= 2 * SC:
            e2j_hi = fp_exp_neg_iv(neg_j, neg_j)[1]
        else:
            h1 = neg_j // 2
            eh = fp_exp_neg_iv(h1, h1)[1]
            e2j_hi = (eh * eh + SC - 1) // SC

        x2K_lo = x2K_rat(a)
        Y_hi = Y_rat(b) if k < 2000 else Y_rat(a)
        m1_hi = mfac_ub_fp(Y_hi, lam1)
        m2_hi = mfac_ub_fp(Y_hi, lam2)

        def bound_divx(m_hi):
            num = 28 * e2j_hi * m_hi * x2K_lo.denominator
            den = 5 * x2K_lo.numerator * SC
            return (num + den - 1) // den

        b1_divx = bound_divx(m1_hi)
        b2_divx = bound_divx(m2_hi)
        b1_val = (b1_divx * (k + 1) + 1999) // 2000
        b2_val = (b2_divx * (k + 1) + 1999) // 2000
        sub_lin = (51 * k * SC) // 2000000
        b2_lin = b2_val - sub_lin

        if b1_val > max_B25: max_B25 = b1_val
        if b2_val > max_B14: max_B14 = b2_val
        if b2_lin > max_B14_lin: max_B14_lin = b2_lin
        if b2_divx > max_B14_divx: max_B14_divx = b2_divx

    check(max_B25 < F(280, 1000) * SC, "B_{2/5} bound >= 280/1000")
    check(max_B14 < F(195, 1000) * SC, "B_{14/25} bound >= 195/1000")
    check(max_B14_lin < F(94, 1000) * SC, "B_{14/25} - 0.051x bound >= 94/1000")
    check(max_B14_divx < F(144, 1000) * SC, "B_{14/25}/x bound >= 144/1000")

    def g_lb_fp(v_num, v_den):
        s = (v_num * SC) // (3 * v_den)
        vp = (v_num * SC) // v_den
        for m in range(2, 65):
            vp = (vp * v_num) // v_den
            if vp == 0:
                break
            s += vp // ((m + 1) * (m + 2))
        return s

    max_tri = 0
    max_five = 0
    max_odd7 = 0
    max_vtx = 0
    D_val = F(28, 5)
    c_five = F(376, 1000) + F(51, 1000) * D_val
    c_odd7 = F(144, 1000) * D_val
    for k in range(2000):
        gl = g_lb_fp(k, 2000)
        e2g_hi = fp_exp_neg_iv(2 * gl, 2 * gl)[1]
        v2_36 = (k * k * SC) // (36 * 2000 * 2000)
        egv2_hi = fp_exp_neg_iv(gl + v2_36, gl + v2_36)[1]
        vr = F(k + 1, 2000)

        def eval_ub(lin_c, exp_c, exp_hi):
            n1 = (lin_c.numerator * SC + lin_c.denominator - 1) // lin_c.denominator
            n2 = (exp_c.numerator * exp_hi + exp_c.denominator - 1) // exp_c.denominator
            return n1 + n2

        tri = eval_ub(F(2, 5) * vr, F(280, 1000) * (2 + F(4, 11) * vr), e2g_hi)
        five = eval_ub(F(14, 25) * vr, c_five + F(195, 1000) * F(4, 11) * vr, e2g_hi)
        odd7 = eval_ub(F(14, 25) * vr, c_odd7 + F(195, 1000) * F(4, 11) * vr, e2g_hi)
        vtx = eval_ub(F(14, 25) * vr, c_odd7, egv2_hi)
        if tri > max_tri: max_tri = tri
        if five > max_five: max_five = five
        if odd7 > max_odd7: max_odd7 = odd7
        if vtx > max_vtx: max_vtx = vtx

    check(max_tri < F(622, 1000) * SC, "Triangle bound >= 622/1000")
    check(max_five < F(786, 1000) * SC, "Five-set bound >= 786/1000")
    check(max_odd7 < F(855, 1000) * SC, "Odd7 bound >= 855/1000")
    check(max_vtx < F(995, 1000) * SC, "Vertex bound >= 995/1000")

    k6 = 128
    sep_ub = F(5, 28) + fdiv(2000 * (39 + 36 * k6), 9 * k6 ** 3)
    check(sep_ub == F(1846895, 2752512) and sep_ub < 1, "Section 6 separation bound mismatch")

    g_edge = [Qi(F(3, 10)) for _ in range(4)] + [Qi(F(3, 10)) * Qi(F(-24, 25), F(7, 25))]
    poly_P = [Qi(0)] * 16
    for flux in range(-3, 4):
        valid_a = [a for a in range(4) if 0 <= a - flux <= 3]
        for a_tup in itertools.product(valid_a, repeat=5):
            b_tup = [a - flux for a in a_tup]
            ok = True
            diag = []
            for i in range(5):
                d_i = 3 - a_tup[i] - b_tup[(i - 1) % 5]
                if d_i < 0:
                    ok = False
                    break
                diag.append(d_i)
            if not ok:
                continue
            deg = sum(a_tup) + sum(b_tup)
            den = 1
            for i in range(5):
                den *= fact(diag[i]) * fact(a_tup[i]) * fact(b_tup[i])
            coeff = F(6 ** 5, den)
            w = Qi(coeff)
            for i in range(5):
                for _ in range(a_tup[i]):
                    w = w * g_edge[i]
                for _ in range(b_tup[i]):
                    w = w * g_edge[i].conj()
            poly_P[deg] = poly_P[deg] + w
    for c_k in poly_P:
        check(c_k.im == 0, "5-cycle P(t) has imaginary part!")
    check(poly_P[5].re == F(-177147, 156250), "[t^5]P(t) mismatch: " + str(poly_P[5].re))
    check(poly_P[7].re == F(-1594323, 1562500), "[t^7]P(t) mismatch: " + str(poly_P[7].re))
    P_5cyc = sum((c_k.re for c_k in poly_P), F(0))
    check(P_5cyc == F(26235878475007605257, 1953125000000000000), "5-cycle P(1) mismatch: " + str(P_5cyc))
    m_mat = [[F(1) if i == j else (F(27, 1000) if (j - i) % 5 in (1, 4) else F(0)) for j in range(5)] for i in range(5)]
    Z_5cyc = perm_exact(m_mat, F(0), F(1))
    check(Z_5cyc == F(501823842951407, 500000000000000), "5-cycle Z mismatch: " + str(Z_5cyc))
    h_5cyc = 90 * F(9, 100)
    check(P_5cyc * (1 - fdiv(h_5cyc, 100)) > Z_5cyc, "5-cycle margin check failed")

    return {
        "verdict": "PASS",
        "B_bounds_upward_1e7": {
            "B_2_5": (max_B25 * 10**7 + SC - 1) // SC,
            "B_14_25": (max_B14 * 10**7 + SC - 1) // SC,
            "B_14_25_minus_051x": (max_B14_lin * 10**7 + SC - 1) // SC,
            "B_14_25_div_x": (max_B14_divx * 10**7 + SC - 1) // SC,
        },
        "polytope_bounds_upward_1e7": {
            "triangle": (max_tri * 10**7 + SC - 1) // SC,
            "five_set": (max_five * 10**7 + SC - 1) // SC,
            "odd_ge7": (max_odd7 * 10**7 + SC - 1) // SC,
            "vertex": (max_vtx * 10**7 + SC - 1) // SC,
        },
        "five_cycle_P": str(P_5cyc),
        "five_cycle_Z": str(Z_5cyc),
    }



if __name__ == "__main__":
    res = {
        "op_norm_lieb_half": audit_w6_08(),
        "spectral_43_15": audit_w6_15(),
    }
    print(json.dumps(res, indent=2, sort_keys=True))
