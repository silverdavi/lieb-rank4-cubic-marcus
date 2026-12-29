# Beta kernel implementation adapted from the supplied W40_A05 verifier.
#!/usr/bin/env python3
"""Exact scalar certificates using integer and rational arithmetic."""
import ast
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path


def check(ok):
    if not ok:
        raise ArithmeticError("check failed")


def audit():
    nodes = ast.walk(ast.parse(Path(__file__).read_text()))
    for node in nodes:
        check(not isinstance(node, ast.Constant) or type(node.value) in (int, str, bool, type(None)))
        check(not isinstance(node, ast.Div))
        if isinstance(node, ast.Name):
            check(node.id not in ("float", "complex", "eval", "exec"))


def harm(n):
    return sum((F(1, j) for j in range(1, n+1)), F(0))


def log_bounds(x):
    x = F(x)
    check(x >= 1)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < (1 << k):
        k -= 1
    z = x * F(1, 1 << k)
    check(1 <= z < 2)

    def series(y):
        t = (y-1) * (y+1)**-1
        check(0 <= t <= F(1, 3))
        lower = sum(2*t**(2*j+1)*F(1, 2*j+1) for j in range(32))
        return lower, lower+2*t**65*F(1, 65)*(1-t*t)**-1
    a, b = series(F(2))
    c, d = series(z)
    return k*a+c, k*b+d


def kernels(r, a, d):
    # p(t) = sum h_l t^l, mean one for Beta(1,r-1).
    m = a+d
    t = [F(1, comb(r-1+j, j)) for j in range(2*m+1)]
    norm = F(factorial(r+m-1), (r-1)*factorial(a)*factorial(d+r-2))
    h = {a+j: norm*(-1)**j*comb(d, j) for j in range(d+1)}
    check(sum(h[l]*t[l] for l in h) == 1)
    f = [sum(h[l]*t[l]*(harm(r-1)-harm(r+l-1)) for l in h)]
    for j in range(1, m+1):
        f.append(F((-1)**(j-1), j)*sum(h[l]*t[l]*comb(l, j) for l in h))
    g = [F(0)]*(m+1)
    for l, x in h.items():
        for k, y in h.items():
            w = x*y*t[l+k]*F(1, comb(l+k, l))
            for j in range(min(l, k)+1):
                g[j] += w*comb(l, j)*comb(k, j)
    g[0] -= 1
    for u in (f, g):
        check(sum(v*t[j] for j, v in enumerate(u)) == 0)
    check(sum(f) == harm(r-1)+harm(a)-harm(r+m-1))
    check(sum(g)+1 == norm**2 * F((r-1)*factorial(2*a)*factorial(2*d+r-2),
                                    factorial(2*m+r-1)))
    # Recompute without the Vandermonde step in the report. For each
    # degree l, condition on one coordinate and retain q^i(1-q)^(l-i).
    u = [F(0)]*(m+1)
    v = [F(0)]*(m+1)
    v[0] = -1
    H = [harm(i) for i in range(r+m)]
    for l, x in h.items():
        moment = {k: y*t[l+k]*F(1, comb(l+k, l)) for k, y in h.items()}
        for i in range(l+1):
            deriv = t[l]*(H[r-1]-H[r+l-1]+H[i])
            prod = sum(z*comb(k+i, i) for k, z in moment.items())
            for j in range(i, l+1):
                weight = x*comb(l, i)*comb(l-i, j-i)*(-1)**(j-i)
                u[j] += weight*deriv
                v[j] += weight*prod
    check(u == f and v == g)
    return f, g


def bernstein(poly):
    n = len(poly)-1
    return [sum(poly[j]*F(comb(i, j), comb(n, j)) for j in range(i+1))
            for i in range(n+1)]


def certify(v, depth=0):
    if min(v) >= 0:
        return 1, depth, min(v)
    check(depth < 16 and v[0] >= 0 and v[-1] >= 0)
    left, right = [v[0]], [v[-1]]
    while len(v) > 1:
        v = [F(1, 2)*(u+w) for u, w in zip(v, v[1:])]
        left.append(v[0])
        right.append(v[-1])
    m, i, x = certify(left, depth+1)
    n, j, y = certify(right[::-1], depth+1)
    return m+n, max(i, j), min(x, y)


slope = F(83, 200)
gamma = slope**-1-1


def test(r, b, a, d, c, margin, curvature=F(0), cap=F(1), diagonal=None):
    n = 3*b
    for k in range(b+1):
        check((1+slope*(k-1))**max(k, 1) >= (factorial(k) if k else 0))
    f, g = kernels(r, a, d)
    # Bound L-C from below, L = log((r)_n / 6^b) - n H_{r-1}.
    B = F(factorial(r+n-1), factorial(r-1)*6**b)
    L = log_bounds(B)[0] - n*harm(r-1)
    C = b*(log_bounds(slope*c**-1)[1]-1+c*gamma)
    # x = |u^*v|, q = x^2. Average over every ordered pair of roots.
    poly = [F(0)]*(2*(a+d)+1)
    for j, (fj, gj) in enumerate(zip(f, g)):
        poly[2*j] = n*fj-gj
    poly[3] -= b*b*c
    poly[0] += L-C
    check(0 <= curvature <= F(3, 8)*b*b*c)
    check(0 < cap <= 1 and margin > 0)
    print("r,b,a,d,c", r, b, a, d, c, "margin", margin, "curvature", curvature,
          "cap", cap, "floor(10^6 (L-C))", (L-C)*10**6//1)

    def prove(label, v):
        leaves, depth, smallest = certify(bernstein(v))
        print(" ", label, "degree", len(v)-1, "leaves", leaves,
              "depth", depth, "floor(10^6 min coefficient)", smallest*10**6//1)

    if diagonal is not None:
        check(cap == 1 and curvature == 0)
        u, v = diagonal
        check((b-1)*u+v >= b*margin)
        off, diag = poly.copy(), poly.copy()
        off[0] -= u
        diag[0] += F(3, 4)*b*c*gamma-v
        diag[2] -= F(3, 4)*b*c*gamma
        prove("off", off)
        prove("diag", diag)
    else:
        poly[0] += c*gamma*b*(1-cap)-margin
        poly[2] -= curvature
        poly[4] += curvature
        prove("all", poly)


def replay():
    for r,b,h,d,c,a,v in [
        (4,6,5,8,F(359,1000),-F(23,100),F(61,50)),
        (5,8,6,13,F(319,1000),None,None),
        (6,10,7,20,F(32,125),None,None),
    ]:
        test(r,b,h,d,c,F(1,100),diagonal=None if a is None else (a,v))
    # The linear density suffices for the remaining finite gaps.
    for r,lo,hi in [(3,5,6),(4,7,8),(5,9,10),(6,12,12)]:
        for b in range(lo,hi+1):
            n=3*b
            L=log_bounds(F(factorial(r+n-1),factorial(r-1)*6**b))[0]-n*harm(r-1)
            a=(n-F(r,r+1))*F(1,b*b)
            t=F(b,r)
            worst=L
            for k in range(1,b+1):
                if k<b:
                    # Concavity of the first twelve factorial root knots.
                    def root(j):
                        if not j:
                            return 0
                        lo,hi=0,(j+1)*10**8
                        while hi-lo>1:
                            mid=(lo+hi)//2
                            if mid**j<=factorial(j)*10**(8*j):
                                lo=mid
                            else:
                                hi=mid
                        return lo
                    check(2*root(k)>=root(k+1)+root(k-1)+2)
                    check(factorial(k+1)**k*2**(k*(k+1))<=factorial(k)**(k+1)*3**(k*(k+1)))
                worst=min(worst,L-b*(log_bounds(factorial(k))[1]*F(1,k)-a*(k-t)))
            check(a<=F(3,2))
            if a*(1+slope*(t-1))>=slope:
                worst=max(worst,L-b*log_bounds(1+slope*(t-1))[1])
            check(worst>0)
            print('linear density rank,b',r,b,'log margin x10^6 floored',worst*10**6//1)
    test(6,11,7,20,F(117,500),F(1))
