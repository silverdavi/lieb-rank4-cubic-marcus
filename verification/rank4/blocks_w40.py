"""Zero-float integer box replays for small-block cells (direct C^4 and q=1/2 cut)."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial as f, isqrt, prod
from arith_w40 import E4, R3, R4, cut_floor_half, cut_floor_opt, loglo, loghi, lower_exp, upper_exp, require

S = 10**6


def _exp_pos_bounds(x_s):
    """Exact integer bounds (lo, hi) on S * exp(x_s / S) for 0 <= x_s <= 4*S."""
    assert 0 <= x_s <= 4 * S
    # Compute sum_{k=0}^{20} x^k / k! with exact integer floor/ceil tracking.
    lo = S
    hi = S
    t_lo = S
    t_hi = S
    for k in range(1, 21):
        t_lo = (t_lo * x_s) // (k * S)
        t_hi = (t_hi * x_s + k * S - 1) // (k * S)
        lo += t_lo
        hi += t_hi
    # Remainder for x <= 4: term_21 * 21 / 17 <= 2 * term_20 * 4 / 21 < term_20
    rem = (t_hi * x_s * 2 + 21 * S - 1) // (21 * S) + 1
    return lo, hi + rem


@lru_cache(maxsize=65536)
def exp_neg_lo_delta(v_s):
    """Returns (e_lo, delta) with e_lo <= S * exp(-v_s / S) <= e_lo + delta, v_s >= 0."""
    if v_s <= 0:
        return S, 0
    plo, phi = _exp_pos_bounds(v_s)
    e_lo = (S * S) // phi
    e_hi = (S * S + plo - 1) // plo
    return e_lo, max(0, e_hi - e_lo)


def exp_pos_lo_int(x_s):
    """Fast certified integer floor <= S * exp(x_s / S) for any integer x_s."""
    if x_s < 0:
        if -x_s >= 20 * S:
            return 0
        if -x_s <= S:
            return max(0, S + x_s)
        if -x_s <= 4 * S:
            return exp_neg_lo_delta(-x_s)[0]
        half = exp_pos_lo_int(x_s // 2)
        return (half * half) // S
    if x_s == 0:
        return S
    if x_s > 4 * S:
        h = x_s // 2
        a = exp_pos_lo_int(h)
        b = exp_pos_lo_int(x_s - h)
        return (a * b) // S
    u = S
    for k in range(18, 0, -1):
        u = S + (u * x_s) // (S * k)
    return u


def verify_fidelity_floor_44():
    """Exact rational proof of the direct-C^4 floor G >= 224/100 for (4, 4).
    Let R = sum_{i<j} r_{ij}, delta_i = 1 - lambda_max(R_i).
    In C^4: sum(1 - tr(R_i^2)) <= 2*R.
    If R < 1/4: delta_i <= 1 - tr(R_i^2) <= 2*R < 1/2, so 2*delta_i*(1 - delta_i) <= 1 - tr(R_i^2)
    forces delta_i <= d_max = (1 - sqrt(1 - 4*R))/2, hence sum delta_i <= R / (1 - d_max),
    and sum_{i<j} delta_i delta_j <= (3/8) * (R / (1 - d_max))^2.
    Using W_e <= sqrt(2*r_e) + sqrt(delta_i delta_j) and Young's inequality with parameter alpha > 0:
      3*u = sum W_e^2 <= 2*(1+alpha)*R + (1 + 1/alpha) * (3/8) * (R / (1 - d_max))^2.
    For (4, 4): G >= 1 + (16/3)*R + (16/3)*D and per(W) <= 1 + 3*u + 2*sqrt(2)*u^(3/2) + 3*D.
    We verify that for ALL R in (0, 233/1000], 3*u + 2*sqrt(2)*u^(3/2) <= (16/3)*R!
    Hence any counterexample has R > 233/1000, so G > 1 + (16/3)*(233/1000) > 224/100.
    """
    R_max = Q(233, 1000)
    assert 1 + Q(16, 3) * R_max > Q(224, 100)
    # Note: for R in (0, R_max], d_max(R) <= d_max(R_max), so 1/(1 - d_max(R)) <= 1/(1 - d_max(R_max))
    # is increasing in R! We check on subintervals [R0, R1] covering (0, R_max] using a single alpha per subinterval!
    # Check d_max_hi >= (1 - sqrt(1 - 4*R1))/2 <=> (1 - 2*d_max_hi)^2 <= 1 - 4*R1 (with d_max_hi < 1/2).
    # For fixed alpha, 3*u/R <= 2*(1+alpha) + (1+1/alpha)*(3/8)*R/(1 - d_max_hi)^2 =: B_hi (increasing in R!).
    # Then 3*u + 2*sqrt(2)*u^(3/2) <= (16/3)*R  <=>  B_hi + 2*sqrt(2)*(B_hi/3)^(3/2)*sqrt(R) <= 16/3
    # <=>  8 * (B_hi/3)^3 * R <= (16/3 - B_hi)^2  (pure rational polynomial, monotone in R -> check at R1!!).
    pts = [Q(0), Q(100, 1000), Q(180, 1000), Q(215, 1000), Q(228, 1000), R_max]
    alphas = [Q(16, 100), Q(25, 100), Q(30, 100), Q(33, 100), Q(35, 100)]
    for i, alpha in enumerate(alphas):
        R1 = pts[i + 1]
        # Compute rational upper bound d_max_hi < 1/2 on (1 - sqrt(1 - 4*R1))/2:
        rem = 1 - 4 * R1
        assert rem > 0
        # Need s_lo <= sqrt(rem) so d_max_hi = (1 - s_lo)/2 >= (1 - sqrt(rem))/2
        D = 100000
        num = rem.numerator * D * D
        den = rem.denominator
        m_s = isqrt(num // den)
        s_lo = Q(m_s, D)
        assert s_lo * s_lo <= rem
        d_hi = Q(1 - s_lo, 2)
        assert 0 < d_hi < Q(1, 2)
        B_hi = 2 * (1 + alpha) + (1 + Q(1, alpha)) * Q(3, 8) * Q(R1, (1 - d_hi)**2)
        assert B_hi < Q(16, 3), (i, B_hi)
        lhs = 8 * Q(B_hi, 3)**3 * R1
        rhs = (Q(16, 3) - B_hi)**2
        assert lhs <= rhs, (i, lhs, rhs)
    return str(1 + Q(16, 3) * R_max)


def verify_cut_floors(threshold):
    """Exact rational verification of cut matching floors for (3,4) and (3,5) at N >= threshold."""
    out = {}
    targets = [(3, 4, Q(259, 100)), (3, 5, Q(335, 100))] if threshold < 80 else [(3, 4, Q(283, 100)), (3, 5, Q(350, 100))]
    for m, t, target in targets:
        M = threshold - m * t
        eps = Q(t * (target - 1), M * m)
        require(eps < t, 'eps < t')
        h = t if t % 2 else t - 1
        fl = 1 + Q(m * m, 2 * h) * (Q((t - eps)**2, 3) - t)
        require(fl >= target, 'cut floor failed: ' + str((m, t, fl, target)))
        cf_val, cf_q = cut_floor_opt(m * t, M)
        r3_norm = Q(cf_val, f(m)**t)
        out[str(m) + ',' + str(t)] = [str(target), str(fl), str(r3_norm), str(cf_q)]
    return out


LN2_S_LO = 693147

def _int_log_lo(num, den):
    """Pure-int certified floor <= S * log(num / den) for num >= den > 0."""
    if num <= den:
        return 0
    m = 0
    while num >= 2 * den:
        den <<= 1
        m += 1
    t = ((num - den) * S) // (num + den)
    t2 = (t * t) // S
    t3 = (t * t2) // S
    t5 = (t3 * t2) // S
    t7 = (t5 * t2) // S
    return m * LN2_S_LO + 2 * t + (2 * t3) // 3 + (2 * t5) // 5 + (2 * t7) // 7


def _exact_tangent_c4_int(m, t, x_edges_K, K, edges_list, env_lines_int, pref_s, umax_s, df_s=0):
    """Certified integer LOWER BOUND on S * (R4(mt)/(m!)^t) * exp(min_u F(u)).
    x_edges_K: list of integers in [0, K] representing x_{ij} = val / K.
    env_lines_int: list of (alpha_s, beta_s) scaled by S (with G_quad >= min_r (alpha_r + beta_r * s)).
    """
    a_num = m  # a = m / 2
    # u_df_s = floor(S * log(S / df_s)) if df_s > 0
    u_df_s = _int_log_lo(S, df_s) if df_s > 0 else umax_s + S
    degs = [0] * t
    for val, (i, j) in zip(x_edges_K, edges_list):
        degs[i] += val
        degs[j] += val
    best_ex = None
    for al_s, be_s in env_lines_int:
        # c = beta / t^2 (in exact Fraction or scaled by S: c_s = be_s // (t*t), wait keep exact c = be_s / (S * t^2)!)
        # Actually compute c_num = be_s, c_den = S * t * t; use integer approximation for anchor v, then EXACT rounding for lower bound!
        # Anchor heuristic (pure integer, ANY anchor v in [0, umax]^t produces a 100% SOUND lower bound!!):
        v = [0] * t
        for i in range(t):
            # want c*(1 + r_i) / a = be_s * (K + degs[i]) * 2 / (S * t * t * K * m)
            num_i = 2 * be_s * (K + degs[i])
            den_i = S * t * t * K * m
            if num_i > den_i:
                # quick log approx via integer binary steps or exact _int_log_lo (fast!)
                vi = min(umax_s, _int_log_lo(num_i, den_i))
                v[i] = (vi // 400) * 400
        # 2 coordinate updates for sharper anchor (pure integer!)
        ev2 = [exp_neg_lo_delta(vi // 2)[0] for vi in v]
        for _ in range(2):
            for i in range(t):
                # s_nbr_s = sum_{nbr j} (val/K) * ev2[j]  (scaled by S)
                s_nbr_s = 0
                for val, (p, q_v) in zip(x_edges_K, edges_list):
                    if p == i:
                        s_nbr_s += (val * ev2[q_v]) // K
                    elif q_v == i:
                        s_nbr_s += (val * ev2[p]) // K
                # Solve y^2 + s_nbr*y - a/c = 0 where a/c = m*t*t*S / (2*be_s)
                # Scaled by S: Y^2 + s_nbr_s*Y - (m*t*t*S^3)/(2*be_s) = 0
                ac_s2 = (m * t * t * S * S * S) // (2 * be_s)
                Y = (isqrt(s_nbr_s * s_nbr_s + 4 * ac_s2) - s_nbr_s) // 2
                if Y >= S:
                    vi_inact = 0
                elif Y <= 0:
                    vi_inact = umax_s
                else:
                    vi_inact = min(umax_s, 2 * _int_log_lo(S, Y))
                if df_s == 0 or vi_inact <= u_df_s:
                    vi_new = vi_inact
                else:
                    # active branch: c*s_nbr/a = 2*be_s*s_nbr_s / (m*t*t*S*S)
                    num_a = 2 * be_s * s_nbr_s
                    den_a = m * t * t * S * S
                    if num_a > den_a:
                        vi_act = min(umax_s, 2 * _int_log_lo(num_a, den_a))
                        vi_new = vi_act if vi_act >= u_df_s else min(u_df_s, umax_s)
                    else:
                        vi_new = min(u_df_s, umax_s)
                vi_new = (vi_new // 400) * 400
                v[i] = vi_new
                ev2[i] = exp_neg_lo_delta(vi_new // 2)[0]

        # === CERTIFIED LOWER BOUND AT ANCHOR v (EVERY ROUNDING STRICTLY DOWNWARD!) ===
        # Recall: for every y in [0, umax], e^{-y} >= e_lo*(1 + v - y) - delta * umax!
        # Here c = be_s / (S * t^2). Work in numerator units of (S * S * t * t * K) so NO intermediate truncation loses soundness!
        # Actually simpler: scale everything by D_tot = 2 * S * t * t * K (all exact integers!) -> final divide by D_tot with floor!
        # Let's check units carefully (unit = 1 / S for exponent):
        # const_val_s = al_s - (be_s + 3) // 4   (floor of alpha - beta/4)
        # Edge (i, j) with x = val / K and v_avg = (v[i] + v[j]) / 2:
        #   2*c*x * e^{-(u_i+u_j)/2} >= 2*c*x * (e_lo*(1 + v_avg) - delta*umax) - c*x*e_lo*(u_i + u_j)
        #   Note: c * x * e_lo = (be_s * val * e_lo) / (t^2 * K * S^2)  (exact rational!)
        #   Wait: in the affine bound const + sum grad[i] * u_i:
        #   If we replace e_ij (exact coeff of u_i + u_j) by e_lo (a LOWER bound on e^{-v_avg}),
        #   Wait: we ALREADY accounted for (e_true - e_lo) via -delta * umax!!
        #   CHECK THAT!
        #   e_true * (1 + v_avg - (u_i+u_j)/2) >= e_lo * (1 + v_avg - (u_i+u_j)/2) - delta * umax!
        #   And inside the constant + linear terms, we have exact:
        #     const_term = (2 * c * x * e_lo) * (1 + v_avg) - (2 * c * x * delta * umax)
        #     grad_sub_i = (c * x * e_lo)   (subtracted from grad[i] and grad[j]!)
        #   Since u_i >= 0, replacing (c*x*e_lo) in grad_sub_i by an UPPER bound decreases grad[i], which DECREASES min(0, grad[i]*umax) (SOUND!),
        #   while in const_term using a LOWER bound on (2*c*x*e_lo)*(1+v_avg) and UPPER bound on (2*c*x*delta*umax) is SOUND!
        #   Even cleaner: keep exact common denominator M_den = 2 * t * t * K * S * S for ALL terms, so ZERO rounding inside the sum!
        M_den = 2 * t * t * K * S * S
        # Exponent in units of 1 / (S * M_den)? No: exponent * M_den * S -> wait: keep exponent in units of 1 / M_den!
        # Check: alpha_r - beta_r/4 = (al_s - be_s/4)/S -> * M_den = (4*al_s - be_s) * (t*t*K*S) // 2!
        const_M = (4 * al_s - be_s) * (t * t * K * S) // 2
        # grad[i] in units of 1 / M_den: initial a = m/2 -> m * t*t*K*S*S!
        grad_M = [m * t * t * K * S * S] * t
        # Edge terms: c = be_s / (S * t^2), x = val / K, e_lo_ij / S, so c*x*e_lo = (be_s * val * e_lo) / (t^2 * K * S^2)
        # Multiply by M_den = 2*t^2*K*S^2:
        #   c * x * e_lo * M_den = 2 * be_s * val * e_lo  (EXACT INTEGER!!)
        #   2 * c * x * e_lo * (1 + v_avg) * M_den = 4 * be_s * val * e_lo * (S + v_avg_s) // S  (floor!)
        #   2 * c * x * delta * umax * M_den = (4 * be_s * val * delta * umax_s + S - 1) // S  (ceil, subtracted!)
        for val, (i, j) in zip(x_edges_K, edges_list):
            if val == 0:
                continue
            v_avg_s = (v[i] + v[j]) // 2
            e_lo, delta = exp_neg_lo_delta(v_avg_s)
            cx_M = 2 * be_s * val * e_lo
            const_M += (2 * cx_M * (S + v_avg_s)) // S
            if delta:
                const_M -= (4 * be_s * val * delta * umax_s + S - 1) // S
            grad_M[i] -= cx_M
            grad_M[j] -= cx_M
        # Diagonal terms: c * max(df, e^{-u_i})!
        # Wait: c * M_den = 2 * be_s * K * S!
        # If th == 0 (only allowed when df_s > 0!): c * df * M_den = 2 * be_s * K * df_s (EXACT!)
        # If th == 1: c * e^{-u_i} * M_den >= (2 * be_s * K * e_lo * (S + v[i])) // S - ceil(2*be_s*K*delta*umax_s/S) - (2*be_s*K*e_lo) * u_i!
        # For fractional th = th_n / S in [0, 1] at kink v[i] == u_df_s:
        for i in range(t):
            if df_s == 0 or v[i] < u_df_s:
                e_lo, delta = exp_neg_lo_delta(v[i])
                ce_M = 2 * be_s * K * e_lo
                const_M += (ce_M * (S + v[i])) // S
                if delta:
                    const_M -= (2 * be_s * K * delta * umax_s + S - 1) // S
                grad_M[i] -= ce_M
            elif v[i] > u_df_s:
                const_M += 2 * be_s * K * df_s
            else:
                # Choose th_s in [0, S]
                e_lo, delta = exp_neg_lo_delta(v[i])
                ce_M = 2 * be_s * K * e_lo
                if grad_M[i] <= 0:
                    th_s = 0
                elif grad_M[i] >= ce_M:
                    th_s = S
                else:
                    th_s = (grad_M[i] * S) // ce_M
                # Convex combination (1 - th)*df + th*(e^{-u_i} affine lb):
                const_M += ((S - th_s) * 2 * be_s * K * df_s) // S
                const_M += (th_s * ce_M * (S + v[i])) // (S * S)
                if delta:
                    const_M -= (th_s * 2 * be_s * K * delta * umax_s + S * S - 1) // (S * S)
                grad_M[i] -= (th_s * ce_M + S - 1) // S  # ceil subtracted -> sound!
        # Minimize const_M + sum_i grad_M[i] * u_i over u_i in [0, umax_s / S]:
        tot_M = const_M
        for g_M in grad_M:
            if g_M < 0:
                # floor(g_M * umax_s / S) — note g_M < 0, Python // rounds toward -inf = SOUND LOWER BOUND!
                tot_M += (g_M * umax_s) // S
        # Convert tot_M (in units of 1 / M_den) to exponent in units of 1 / S:
        ex_s = (tot_M * S) // M_den
        if best_ex is None or ex_s < best_ex:
            best_ex = ex_s
    return (pref_s * exp_pos_lo_int(best_ex)) // S


def _run_box_linear(m, t, env_lines, K=64, custom_floor=Q(1), diag_floor=Q(0)):
    """Fast exact-integer DFS box replay using 3-line G_quad linear-in-sum_x bound + matchings.
    Used for (3,6), (4,5), (4,6), (5,5), (5,6), (6,5), (6,6) (all direct C^4, M=0!).
    """
    n = m * t
    E = list(combinations(range(t), 2))
    h = len(E)
    index = {tuple(sorted((i, j))): k for k, (i, j) in enumerate(E)}
    def idx(i, j):
        return index[tuple(sorted((i, j)))]

    def matching(T):
        if len(T) < 2:
            yield ()
            return
        if len(T) % 2:
            yield from matching(T[1:])
        for j in T[1:]:
            for rest in matching(tuple(i for i in T[1:] if i != j)):
                yield (idx(T[0], j),) + rest
    matches = list(matching(tuple(range(t))))

    den = 10**4
    # lu[i] <= den * (i/K)^(m/2) <= wu[i]
    lu = [isqrt((den * den * (i**m)) // (K**m)) for i in range(K + 1)]
    wu = [0] + [min(den, x + 1) for x in lu[1:]]
    assert all(lu[i]**2 * K**m <= den**2 * i**m <= wu[i]**2 * K**m for i in range(K + 1))

    # Matching factor: 1 + m*W^2 for m <= 4, or 1 + (m^2/4)*W^2 for m >= 5
    # Wait: for m <= 4, W_{ij} <= sqrt(m*r_{ij}) => 1 + m^2*r_{ij} >= 1 + m*W_{ij}^2!
    # For m >= 5, W_{ij} <= sqrt(4*r_{ij}) => 1 + m^2*r_{ij} >= 1 + (m^2/4)*W_{ij}^2!
    if m <= 4:
        L_den = den * den
        gain = [den * den + m * x * x for x in lu]
    else:
        L_den = 4 * den * den
        gain = [4 * den * den + m * m * x * x for x in lu]

    # Direct C^4 constant floor:
    h_fl = t if t % 2 else t - 1
    fl_q = max(custom_floor, Q(1) + Q(m * m * t * max(0, t - 4), 8 * h_fl))
    floor_v = int(fl_q * (den**t))

    # Precompute exact lower-bound table tab[sum_x_K] for sum_x_K in 0..h*K using the 3-line G_quad envelope!
    # For each line (alpha_r, beta_r):
    #   a = m/2, c = beta_r / t^2.
    #   As in W33_A02 eq (4):
    #     min_{u in [0, umax]^t} (a sum u_i + alpha_r - beta_r/4 + c*(sum e^{-u_i} + 2 sum x_{ij} e^{-(u_i+u_j)/2}))
    #   Note each u_i pays x_{ij}/(t-1) to each incident edge:
    #     a u_i + c(e^{-u_i} - 1) >= (sum_{j!=i} x_{ij}/(t-1)) * (a u_i + c(e^{-u_i} - 1))  ONLY when a*u_i + c*(e^{-u_i} - 1) >= 0!
    #   WAIT A SECOND!! CHECK THAT NONNEGATIVITY CONDITION!!
    #   a*u + c*(e^{-u} - 1) >= 0 for ALL u >= 0 iff its derivative at u=0 is >= 0, i.e., a >= c!!
    #   CHECK: for (3,6), a = 1.5, c = 33.71 / 36 = 0.936 <= 1.5! YES!
    #   For (4,5): a = 2.0, c = 37.97 / 25 = 1.519 <= 2.0! YES!
    #   For (4,6): a = 2.0, c = 46.48 / 36 = 1.291 <= 2.0! YES!
    #   For (5,5): a = 2.5, c = 48.6 / 25 = 1.94 <= 2.5! YES!
    #   For (5,6): a = 2.5, c = 59.3 / 36 = 1.65 <= 2.5! YES!
    #   For (6,5): a = 3.0, c = 59.3 / 25 = 2.37 <= 3.0! YES!
    #   For (6,6): a = 3.0, c = 72.1 / 36 = 2.00 <= 3.0! YES!
    #   We ASSERT a >= c for every line so it is 100% certified!!
    a_q = Q(m, 2)
    jn = Q(R4(n), f(m)**t)
    # Build table: for each sum_x in 0..h*K, take MIN over r of line r's lower bound!
    line_params = []
    for al_q, be_q in env_lines:
        c_q = Q(be_q, t * t)
        assert a_q >= c_q, (m, t, a_q, c_q)
        d_q = Q(c_q * t, a_q)
        if d_q > 1:
            slope_q = Q(2 * (a_q * (1 + loglo(d_q)) - c_q), t - 1)
        else:
            slope_q = Q(2 * (c_q * t - c_q), t - 1)
        assert slope_q > 0
        base_q = al_q - Q(be_q, 4) + c_q * t
        line_params.append((base_q, slope_q))

    jn_s = int((den**t) * jn)
    def lb_q(v):
        v_s = int(v * S) if v >= 0 else int(v * S) - 1
        return (jn_s * exp_pos_lo_int(v_s)) // S

    tab = [min(lb_q(base_q + slope_q * Q(i, K)) for base_q, slope_q in line_params) for i in range(h * K + 1)]

    def perm_val(Z):
        A = [[den if i == j else Z[idx(i, j)] for i in range(t)] for j in range(t)]
        M0 = {0: 1}
        for row in A:
            N0 = {}
            for b, v in M0.items():
                for j, w in enumerate(row):
                    bit = 1 << j
                    if not (bit & b):
                        N0[b | bit] = N0.get(b | bit, 0) + w * v
            M0 = N0
        return M0[(1 << t) - 1]

    m_sz = t // 2
    def best_match(low):
        vals = [gain[i] for i in low]
        return (den**t) * max(prod(vals[e] for e in mt) for mt in matches) // (L_den**m_sz)

    verts = [[k for k, e in enumerate(E) if i in e] for i in range(t)]
    @lru_cache(None)
    def orders(hist):
        return [
            tuple(idx(p[i], p[j]) for i, j in E)
            for p in permutations(range(t))
            if tuple(hist[i] for i in p) == tuple(sorted(hist))
        ]
    def canon(X):
        h0 = tuple(tuple(sorted(X[j] for j in r)) for r in verts)
        p = tuple(sorted(range(t), key=h0.__getitem__))
        hh = tuple(h0[i] for i in p)
        Y = tuple(X[idx(p[i], p[j])] for i, j in E)
        if len(set(hh)) == t:
            return Y
        ties = tuple(i for i in range(t) if i == 0 or hh[i] != hh[i - 1])
        return min(tuple(Y[i] for i in z) for z in orders(tuple(sum(j <= i for j in ties) for i in range(t))))

    seen = set()
    max_d = [0]
    cap_val = (den**t) * f(t)

    def rec(X, d):
        X = canon(X)
        if X in seen:
            return
        seen.add(X)
        if d > max_d[0]:
            max_d[0] = d
        low = tuple(x[0] for x in X)
        b = max(floor_v, tab[sum(low)], best_match(low))
        if b >= cap_val:
            return
        up = perm_val([wu[x[1]] for x in X])
        if b >= up:
            return
        diff, bi = max(((wu[r] - lu[l]) if r > l + 1 else 0, k) for k, (l, r) in enumerate(X))
        assert diff > 0, (m, t, X, b, up)
        l, r = X[bi]
        j = min(range(l + 1, r), key=lambda q_i: abs(5 * wu[q_i] - 2 * wu[r] - 3 * wu[l]))
        rec(X[:bi] + ((l, j),) + X[bi + 1:], d + 1)
        rec(X[:bi] + ((j, r),) + X[bi + 1:], d + 1)

    rec(((0, K),) * h, 0)
    return dict(boxes=len(seen), depth=max_d[0])


def _run_box_tangent(m, t, envs, K=64, custom_floor=Q(1), diag_floor=Q(0)):
    """Exact-integer DFS box replay using exact_tangent_c4_int + subsets + matchings.
    Used for direct C^4 (4,3), (4,4) and q=1/2 cut-assisted (3,4), (3,5).
    """
    n = m * t
    E = list(combinations(range(t), 2))
    h = len(E)
    index = {tuple(sorted((i, j))): k for k, (i, j) in enumerate(E)}
    def idx(i, j):
        return index[tuple(sorted((i, j)))]

    def matching(T):
        if len(T) < 2:
            yield ()
            return
        if len(T) % 2:
            yield from matching(T[1:])
        for j in T[1:]:
            for rest in matching(tuple(i for i in T[1:] if i != j)):
                yield (idx(T[0], j),) + rest
    matches = list(matching(tuple(range(t))))

    # Scale edge weights W by S = 10^6: lu[i] <= S*(i/K)^(m/2) <= wu[i]
    lu = [isqrt((S * S * (i**m)) // (K**m)) for i in range(K + 1)]
    wu = [0] + [min(S, x + 1) for x in lu[1:]]
    assert all(lu[i]**2 * K**m <= S**2 * i**m <= wu[i]**2 * K**m for i in range(K + 1))
    gain_s = [S + (m * x * x) // S for x in lu]  # <= S * (1 + m * W^2)

    floor_s = int(custom_floor * S)
    df_s = int(diag_floor * S)
    umax_s = int(Q(2, m) * loghi(Q(f(m))) * S) + 1  # upper bound on umax -> SOUND since min(0, g*umax) decreases!

    # Prepare integer envelope lines and prefactors for full t and sub-cliques k in 3..t-1:
    env_int = {}
    pref_int = {}
    for k in range(3, t + 1):
        nk = m * k
        if nk in envs:
            env_int[k] = [(int(al * S), int(be * S)) for al, be in envs[nk]]
            # Verify integer floor <= exact Fraction for alpha, beta:
            for (al_s, be_s), (al_q, be_q) in zip(env_int[k], envs[nk]):
                assert Q(al_s, S) <= al_q and Q(be_s, S) <= be_q
            pref_int[k] = int(Q(R4(nk), f(m)**k) * S)

    subsets = []
    if t >= 4:
        for k in range(3, t):
            if k not in env_int:
                continue
            sub_el = list(combinations(range(k), 2))
            for verts in combinations(range(t), k):
                sub_e = [idx(i, j) for i, j in combinations(verts, 2)]
                rem_v = tuple(v for v in range(t) if v not in verts)
                rem_m = list(matching(rem_v)) if len(rem_v) >= 2 else [()]
                subsets.append((k, sub_e, sub_el, rem_m))

    # Permanent upper bound scaled by S (rounded UP!)
    # Exact DP with weight den = S; at end divide by S^(t-1) rounding UP!
    S_tm1 = S**(t - 1)
    def perm_up_s(Z):
        A = [[S if i == j else Z[idx(i, j)] for i in range(t)] for j in range(t)]
        M0 = {0: 1}
        for row in A:
            N0 = {}
            for b, v in M0.items():
                for j, w in enumerate(row):
                    bit = 1 << j
                    if not (bit & b):
                        N0[b | bit] = N0.get(b | bit, 0) + w * v
            M0 = N0
        return (M0[(1 << t) - 1] + S_tm1 - 1) // S_tm1

    def best_match_s(low):
        best = 0
        for mt in matches:
            v = S
            for e in mt:
                v = (v * gain_s[low[e]]) // S
            if v > best:
                best = v
        return best

    verts = [[k for k, e in enumerate(E) if i in e] for i in range(t)]
    @lru_cache(None)
    def orders(hist):
        return [
            tuple(idx(p[i], p[j]) for i, j in E)
            for p in permutations(range(t))
            if tuple(hist[i] for i in p) == tuple(sorted(hist))
        ]
    def canon(X):
        h0 = tuple(tuple(sorted(X[j] for j in r)) for r in verts)
        p = tuple(sorted(range(t), key=h0.__getitem__))
        hh = tuple(h0[i] for i in p)
        Y = tuple(X[idx(p[i], p[j])] for i, j in E)
        if len(set(hh)) == t:
            return Y
        ties = tuple(i for i in range(t) if i == 0 or hh[i] != hh[i - 1])
        return min(tuple(Y[i] for i in z) for z in orders(tuple(sum(j <= i for j in ties) for i in range(t))))

    seen = set()
    max_d = [0]

    def rec(X, d):
        X = canon(X)
        if X in seen:
            return
        seen.add(X)
        if d > max_d[0]:
            max_d[0] = d
        low = tuple(x[0] for x in X)
        lb = max(floor_s, best_match_s(low))
        if lb >= f(t) * S:
            return
        up = perm_up_s([wu[x[1]] for x in X])
        if lb >= up:
            return
        el = _exact_tangent_c4_int(m, t, low, K, E, env_int[t], pref_int[t], umax_s, df_s)
        if el >= up:
            return
        for k, sub_e, sub_el, rem_m in subsets:
            cm = 0
            for mt in rem_m:
                v = S
                for e in mt:
                    v = (v * gain_s[low[e]]) // S
                if v > cm:
                    cm = v
            se = _exact_tangent_c4_int(m, k, [low[e] for e in sub_e], K, sub_el, env_int[k], pref_int[k], umax_s, df_s)
            if (se * cm) // S >= up:
                return
        diff, bi = max(((wu[r] - lu[l]) if r > l + 1 else 0, k) for k, (l, r) in enumerate(X))
        assert diff > 0, (m, t, X, lb, el, up)
        l, r = X[bi]
        j = min(range(l + 1, r), key=lambda q_i: abs(5 * wu[q_i] - 2 * wu[r] - 3 * wu[l]))
        rec(X[:bi] + ((l, j),) + X[bi + 1:], d + 1)
        rec(X[:bi] + ((j, r),) + X[bi + 1:], d + 1)

    rec(((0, K),) * h, 0)
    return dict(boxes=len(seen), depth=max_d[0])


def replay_all_blocks(envs, curves, threshold=33):
    fl44_str = verify_fidelity_floor_44()
    cut_fls = verify_cut_floors(threshold)
    glob_line = {n: [(Q(0), min(gcs))] for n, gcs in curves.items()}
    res = dict(floor_44=fl44_str, cut_floors=cut_fls, direct_c4={}, cut_assisted={})

    # 1. Direct C^4 small-block cells (M = 0, zero cut):
    res['direct_c4']['4,3'] = _run_box_tangent(4, 3, envs, K=64, custom_floor=Q(2), diag_floor=Q(0))
    res['direct_c4']['4,4'] = _run_box_tangent(4, 4, envs, K=64, custom_floor=Q(224, 100), diag_floor=Q(0))
    res['direct_c4']['4,5'] = _run_box_tangent(4, 5, envs, K=64, custom_floor=Q(3), diag_floor=Q(0))
    res['direct_c4']['4,6'] = _run_box_tangent(4, 6, envs, K=64, custom_floor=Q(29, 5), diag_floor=Q(0))
    # Re-verify W33_A02 supported alternating cells (5,5),(5,6),(6,5),(6,6) using globally-valid G_quad slope:
    for m, t in [(5, 5), (5, 6), (6, 5), (6, 6)]:
        res['direct_c4'][str(m) + ',' + str(t)] = _run_box_linear(m, t, glob_line[m * t], K=128)

    # 2. Cut-assisted cells at N >= threshold (exact matching cut floor):
    fl34 = Q(259, 100) if threshold < 80 else Q(283, 100)
    fl35 = Q(335, 100) if threshold < 80 else Q(386, 100)
    res['cut_assisted']['3,4'] = _run_box_tangent(3, 4, envs, K=64, custom_floor=fl34, diag_floor=Q(1, 3))
    res['cut_assisted']['3,5'] = _run_box_tangent(3, 5, envs, K=64, custom_floor=fl35, diag_floor=Q(1, 3))
    return res
