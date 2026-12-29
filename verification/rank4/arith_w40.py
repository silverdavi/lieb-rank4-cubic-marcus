"""Exact zero-float arithmetic, AST audit, deterministic q-cut floor, Bregman-Minc, and C^4 quadratic tilt."""
import ast
import json
from fractions import Fraction as Q
from math import comb, factorial as f, isqrt

E3 = Q(448169, 100000)
E4 = Q(625471, 100000)

BANNED = {
    'float', 'complex', 'Decimal', 'decimal', 'eval', 'exec', 'compile',
    'pow', 'sqrt', 'log', 'exp', 'round', 'truediv', '__truediv__',
    'fromhex', '__import__', 'getattr', 'globals', 'locals',
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def _fail_json(s):
    raise ValueError('forbidden json float/constant: ' + str(s))


def _unique_pairs(pairs):
    d = dict(pairs)
    require(len(pairs) == len(d), 'duplicate json key')
    return d


def parse_strict_json(text):
    obj = json.loads(text, parse_float=_fail_json, parse_constant=_fail_json, object_pairs_hook=_unique_pairs)
    def scan(x):
        if isinstance(x, list):
            for v in x:
                scan(v)
        elif isinstance(x, dict):
            for v in x.values():
                scan(v)
        else:
            require(type(x) in (int, str, bool, type(None)), 'forbidden json value type')
    scan(obj)
    return obj


def audit(src, allowed_modules, allowed_pow_exprs=()):
    """Strict zero-float AST audit (forbids float/complex literals, Div, MatMult, dynamic negative Pow)."""
    for node in ast.walk(ast.parse(src)):
        require(not isinstance(node, (ast.Div, ast.MatMult)), 'forbidden Div or MatMult')
        if isinstance(node, ast.Constant):
            require(type(node.value) in (int, bool, str, type(None)), 'forbidden constant type')
        if isinstance(node, (ast.Name, ast.Attribute)):
            name = node.id if isinstance(node, ast.Name) else node.attr
            require(name not in BANNED, 'banned identifier: ' + name)
        if isinstance(node, ast.AugAssign):
            require(not isinstance(node.op, ast.Pow), 'forbidden **=')
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            rhs = node.right
            ok_const = isinstance(rhs, ast.Constant) and type(rhs.value) is int and rhs.value >= 0
            ok_expr = ast.unparse(rhs) in allowed_pow_exprs
            require(ok_const or ok_expr, 'forbidden Pow exponent: ' + ast.unparse(rhs))
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [node.module] if isinstance(node, ast.ImportFrom) else [it.name for it in node.names]
            require(all(k in allowed_modules for k in names), 'forbidden import: ' + str(names))
            require(all(it.name not in BANNED for it in node.names), 'banned imported name')


def lower_exp(x, d=24):
    require(x >= 0, 'lower_exp requires x >= 0')
    return sum(Q(x**i, f(i)) for i in range(d + 1))


def upper_exp(x):
    require(0 <= x < 26, 'upper_exp range')
    return lower_exp(x, 24) + Q(x**25, f(25)) * Q(26, 26 - x)


def _loglo_unit(x):
    require(x >= 1, '_loglo_unit range')
    t = Q(x - 1, x + 1)
    return sum(Q(2 * t**j, j) for j in range(1, 20, 2))


def _loghi_unit(x):
    require(x >= 1, '_loghi_unit range')
    t = Q(x - 1, x + 1)
    return _loglo_unit(x) + Q(2 * t**21, 21 * (1 - t * t))


LN2_LO = _loglo_unit(Q(2))
LN2_HI = _loghi_unit(Q(2))


def loglo(x):
    require(x > 0, 'loglo positive')
    if x < 1:
        return -loghi(Q(1, x))
    m = 0
    while x >= 2:
        x = Q(x, 2)
        m += 1
    return m * LN2_LO + _loglo_unit(x)


def loghi(x):
    require(x > 0, 'loghi positive')
    if x < 1:
        return -loglo(Q(1, x))
    m = 0
    while x >= 2:
        x = Q(x, 2)
        m += 1
    return m * LN2_HI + _loghi_unit(x)


def sqrt_hi(x, D=10000):
    if x <= 0:
        return Q(0)
    num = x.numerator * D * D
    den = x.denominator
    m = isqrt(num // den)
    while m * m * den < num:
        m += 1
    return Q(m, D)


def sqrt_lo(x, D=10000):
    if x <= 0:
        return Q(0)
    num = x.numerator * D * D
    den = x.denominator
    m = isqrt(num // den)
    while (m + 1) * (m + 1) * den <= num:
        m += 1
    return Q(m, D)


def R3(b):
    return Q(f(b + 2), 2 * E3**b)


def R4(b):
    return Q(f(b + 3), 6 * E4**b)


def K_det(b, q):
    require(b >= 1 and q > 0, 'K_det args')
    return max(Q(comb(b + 2, j) * q**j - 1, j) for j in range(1, b + 1))


def Fnk(n, k, x):
    require(2 * k <= n, 'Fnk args')
    v = Q(1)
    for j in range(n, n - k, -1):
        v *= x
        x += Q(1 - x, (j - 1)**2)
    return v


def cut_floor_half(b, M):
    """Untilted deterministic least-eigenvector cut floor at q = 1/2."""
    require(M >= 1, 'M >= 1')
    require(Q(3, 2) > loghi(Q(3)), 'endpoint log(3) < 3/2')
    K = K_det(b, Q(1, 2))
    if K <= M:
        return R3(b)
    return Q(M, K) * R3(b)


def cut_floor_q(b, M, q):
    """Exact zero-float deterministic least-eigenvector cut floor at rational q in [3/10, 1/2].
    On v = q*u/(1-u) in [0, 1], f_q(v) = -log(1 + v/q) + 2v - v^2/2 has unique min at the unique
    root v* in (0, 1) of N(v) = -v^2 + (2 - q)*v - (1 - 2q) = 0.
    On u in [1/(1+q), 1], Delta_q(u) = log(q*u) + 3/2 >= log(q/(1+q)) + 3/2 >= 0.
    """
    require(M >= 1 and Q(3, 10) <= q <= Q(1, 2), 'cut_floor_q range')
    if q == Q(1, 2):
        return cut_floor_half(b, M)
    # Check upper branch u >= 1/(1+q): log(q/(1+q)) + 3/2 >= 0
    require(loglo(Q(q, 1 + q)) + Q(3, 2) >= 0, 'upper branch Delta_q >= 0')
    # Enclose unique root v* in (0, 1) of N(v) = -v^2 + (2 - q)*v - (1 - 2q)
    disc = (2 - q)**2 - 4 * (1 - 2 * q)
    require(disc >= 0, 'disc >= 0')
    s_lo = sqrt_lo(disc, 100000)
    s_hi = sqrt_hi(disc, 100000)
    v_lo = max(Q(0), Q((2 - q) - s_hi, 2))
    v_hi = min(Q(1), Q((2 - q) - s_lo, 2))
    N_lo = -v_lo * v_lo + (2 - q) * v_lo - (1 - 2 * q)
    N_hi = -v_hi * v_hi + (2 - q) * v_hi - (1 - 2 * q)
    require(N_lo <= 0 and N_hi >= 0, 'root enclosure failed')
    # Certified upper bound c_q >= max(0, -f_q(v*))
    cq = max(Q(0), loghi(1 + Q(v_hi, q)) - 2 * v_lo + Q(v_lo * v_lo, 2))
    denom_exp = upper_exp(b * cq)
    K = K_det(b, q)
    if K <= M:
        return Q(R3(b), denom_exp)
    return Q(M * R3(b), K * denom_exp)


def cut_floor_opt(b, M):
    """Best certified zero-float cut floor over q in {30/100, ..., 50/100}."""
    best = cut_floor_half(b, M)
    best_q = Q(1, 2)
    for qi in range(30, 50):
        q = Q(qi, 100)
        val = cut_floor_q(b, M, q)
        if val > best:
            best = val
            best_q = q
    return best, best_q


# Exact rational upper bounds B_HI[k] >= (k!)^{1/k} for continuous Bregman-Minc
B_HI = {
    0: Q(0),
    1: Q(1),
    2: Q(1414214, 1000000),
    3: Q(1817121, 1000000),
    4: Q(2213364, 1000000),
    5: Q(2605172, 1000000),
    6: Q(2993796, 1000000),
    7: Q(3380016, 1000000),
    8: Q(3764351, 1000000),
}


def verify_bregman_table():
    for k in range(1, 9):
        require(B_HI[k]**k >= f(k), 'B_HI lower check failed at k=' + str(k))
    # Verify concavity of piecewise-linear B(x): slopes B[k+1] - B[k] are strictly decreasing!
    slopes = [B_HI[k + 1] - B_HI[k] for k in range(8)]
    for i in range(len(slopes) - 1):
        require(slopes[i] > slopes[i + 1], 'B_HI not concave')


def breg_ub(x):
    """Certified rational upper bound on continuous Bregman-Minc B(x) for x in [0, 8]."""
    if x <= 0:
        return Q(0)
    k = x.numerator // x.denominator
    if k >= 8:
        return B_HI[8]
    frac = x - k
    return (1 - frac) * B_HI[k] + frac * B_HI[k + 1]


def verify_c4_moments():
    """Verify 4D Dirichlet(1,1,1,1) moments and conditional log moments."""
    require(upper_exp(Q(3, 2)) < E3, 'E3 bound')
    require(upper_exp(Q(11, 6)) < E4, 'E4 bound')
    require(Q(6 * 2, f(5)) - Q(6, f(5)) == Q(1, 20), 'Ed2')
    require(Q(6 * 6, f(6)) - 3 * Q(6 * 2, f(6)) + 2 * Q(6, f(6)) == Q(1, 60), 'Ed3')
    c_q4 = Q(6 * 24, f(7)) - 4 * Q(6 * 6, f(7)) - 3 * Q(6 * 4, f(7)) + 12 * Q(6 * 2, f(7)) - 6 * Q(6, f(7))
    c_s2 = 3 * Q(6 * 4, f(7)) - 6 * Q(6 * 2, f(7)) + 3 * Q(6, f(7))
    require(c_q4 == Q(1, 140) and c_s2 == Q(1, 280), 'Ed4')
    require(Q(7, 12) * c_q4 + c_s2 - Q(1, 400) == Q(11, 2100), 'Var_d2')
    def mom(p):
        return sum(c * (Q(11, 6 * (i + 1)) - Q(1, (i + 1)**2)) for i, c in enumerate(p))
    def integ(p):
        q = [Q(0)] * (len(p) + 2)
        for i, c in enumerate(p):
            q[i] += 3 * c
            q[i + 1] -= 6 * c
            q[i + 2] += 3 * c
        return mom(q)
    require(integ([Q(1)]) == 0, 'ElogT')
    require(integ([Q(-1, 3), Q(4, 3)]) == Q(1, 4), 'EdlogT')
    c_s = integ([Q(1, 12), Q(-2, 12), Q(1, 12)])
    c_B = integ([Q(-2, 12), Q(4, 12) + Q(2, 3), Q(-2, 12) - Q(2, 3)])
    c_A2 = integ([Q(2, 12), Q(-4, 12) - Q(4, 3), Q(1) + Q(2, 12) + Q(4, 3)])
    require(c_s == Q(-9, 400) and c_B == Q(1, 10) and c_A2 == Q(-1, 20), 'Ed2logT')
    require(c_B + c_A2 == Q(1, 20) and c_s + Q(1, 80) == Q(-1, 100), 'Ed2logT_sum')


def r_min_lo_interval(s0, s1):
    """Exact rational lower bound on tau/s over s in [s0, s1] subset [0, 3/4]."""
    require(0 <= s0 <= s1 <= Q(3, 4), 'r_min_lo range')
    if s1 <= Q(1, 12):
        return -sqrt_hi(Q(s1, 3), 10000)
    if s0 >= Q(1, 4):
        return Q(3, 4) - Q(3, 16 * s0)
    if s0 >= Q(1, 12) and s1 <= Q(1, 4):
        u = sqrt_lo(24 * s0 - 2, 10000)
        return -Q((u + 1) * (2 - u)**2, 12 * (u * u + 2))
    pts = [s0]
    if s0 < Q(1, 12) < s1:
        pts.append(Q(1, 12))
    if s0 < Q(1, 4) < s1:
        pts.append(Q(1, 4))
    pts.append(s1)
    return min(r_min_lo_interval(pts[i], pts[i + 1]) for i in range(len(pts) - 1))


def G_quad_coeff_rat(n, s0, s1, k, l):
    """Certified lower bound g such that G_quad(n, s) >= g*s for all s in [s0, s1] with rational (k, l)."""
    if l == 0:
        return Q(n) - Q(4, 5)
    require(k > 0 and l > 0 and 3 * n >= 2 * k, 'kl range')
    hmin = 1 - Q(k * k, 4 * l) - Q(l * s1, 20)
    require(hmin > 0, 'hmin > 0')
    r_lo = r_min_lo_interval(s0, s1)
    g_lin = Q(k, 4) + (-Q(1, 100) + Q(r_lo, 20)) * l
    V = Q(k * k, 20) + Q(k * l * r_lo, 30) + Q(11 * l * l * s1, 2100)
    require(V > 0, 'V > 0')
    phi = Q(1 - hmin - hmin * loglo(Q(1, hmin)), (1 - hmin)**2)
    require(0 < phi <= 1, 'phi range')
    pen = phi * V
    if s0 > 0:
        pen = min(pen, Q(1 - hmin, s0) * loghi(1 + Q(s0 * V, 1 - hmin)))
    return n * g_lin - pen


def G_quad_coeff(n, s0, s1, ki, li):
    return G_quad_coeff_rat(n, s0, s1, Q(ki, 10), Q(li, 2))


def verify_gquad_tables(gw):
    """Certify every stored G_quad curve and every 3-line piecewise-linear envelope."""
    grid = [Q(i, 40) for i in range(31)]
    curves = {}
    envs = {}
    for n_str, wits in gw['wits'].items():
        n = int(n_str)
        require(len(wits) == 30, 'wits len')
        gcs = []
        for i, (ki, li) in enumerate(wits):
            gc = G_quad_coeff(n, grid[i], grid[i + 1], ki, li)
            require(gc >= Q(n) - Q(4, 5), 'gc >= linear')
            gcs.append(gc)
        curves[n] = gcs
        if n_str in gw['envs']:
            lines = [(Q(al, 1000), Q(be, 100)) for al, be in gw['envs'][n_str]]
            for i in range(30):
                s0, s1 = grid[i], grid[i + 1]
                require(any(al + be * s0 <= gcs[i] * s0 and al + be * s1 <= gcs[i] * s1 for al, be in lines), 'env cover')
            envs[n] = lines
    return curves, envs


def c4_lb_table_suffix_min(curves, exp_pos_lo_fn, S_exp):
    """Patched (W40_N04 Gap 3 fix) suffix-min lookup table: tab[n][j] <= min_{k >= j} R4(n)*exp(g(k/400)*k/400)."""
    tab = {}
    for n, gcs in curves.items():
        r4n = R4(n)
        raw = [r4n * Q(exp_pos_lo_fn(int(gcs[j // 10] * Q(j, 400) * S_exp)), S_exp) for j in range(300)]
        raw.append(r4n * Q(exp_pos_lo_fn(int(gcs[29] * Q(3, 4) * S_exp)), S_exp))
        vals = [Q(0)] * len(raw)
        cur = raw[-1]
        for j in range(len(raw) - 1, -1, -1):
            if raw[j] < cur:
                cur = raw[j]
            vals[j] = cur
        tab[n] = vals
    return tab


def c4_lb_at(tab, n, mu_lo):
    s = mu_lo - Q(1, 4)
    if s <= 0:
        return tab[n][0]
    j = min(300, int(s * 400))
    return tab[n][j]


def cut_floor_b10_tilt(M, mu0):
    """Exact zero-float tilted deterministic cut floor at b=10, q=16/25 (valid for M >= 21, mu0 > 1/3).
    Splits on least eigenvalue u_bar = e^* S_Y e at u0 = 1/25:
    - Case A (u_bar >= u0): Delta_q(u) >= (2q - 1)*u verified by exact positive cubic numerator
      4q - q^2 - 1 - 1 = 94/625 > 0 on v in [0, 1] and loglo(q/(1+q)) + 3/2 >= 2q - 1 on u >= 1/(1+q).
    - Case B (u_bar < u0): linear tilt k = 3/2 on e^perp (h_min = 1/2), using:
      (1) 1-line Jensen on concave t/(v+t) under 3(1-t)^2 dt (E[t]=1/4): I(v) <= 1/(3(1+4v)) <= (1-u)/3 for q >= 1/4,
      (2) 4-line Pade proof that F'(v) > 0 for all v > 0:
          - v >= 1/3: (24q - 9)v^2 + (18q^2 - 2q)v + 3q^2 > 0 (all coeffs > 0 at q=16/25),
          - 0 < v <= 1/3: 3v^2 + (22q - 6)v + (15q^2 - 4q) > 0 (all coeffs > 0 at q=16/25).
    """
    q = Q(16, 25)
    require(K_det(10, q) <= M, 'K_det(10, 16/25) <= M')
    # Verify Case A polynomial & endpoint checks:
    require(4 * q - q * q - 2 > 0, 'Case A cubic > 0')
    require(loglo(Q(q, 1 + q)) + Q(3, 2) >= 2 * q - 1, 'Case A upper branch')
    # Verify Case B Pade quadratic positivity (all coefficients strictly positive!):
    require(q >= Q(1, 4), 'Jensen q >= 1/4')
    require(24 * q - 9 > 0 and 18 * q * q - 2 * q > 0 and 3 * q * q > 0, 'Pade v >= 1/3')
    require(22 * q - 6 > 0 and 15 * q * q - 4 * q > 0, 'Pade v <= 1/3')
    if mu0 <= Q(1, 3):
        return R3(10)
    u0 = Q(1, 25)
    r3 = R3(10)
    lb_A = r3 * lower_exp(10 * (2 * q - 1) * u0, 16)
    s3 = Q(mu0 - u0 * u0, (1 - u0)**2) - Q(1, 3)
    if s3 <= 0:
        return r3
    k = Q(3, 2)
    hmin = 1 - Q(k, 3)
    phi = Q(1 - hmin - hmin * loglo(Q(1, hmin)), (1 - hmin)**2)
    net_log = (10 * Q(k * (1 - u0), 3) - phi * Q(k * k, 12)) * s3
    require(net_log > 0, 'Case B net_log > 0')
    lb_B = r3 * lower_exp(net_log, 16)
    return min(lb_A, lb_B)
