#!/usr/bin/env python3
"""Exact finite certificates. No dependency beyond the standard library."""
import ast
from math import factorial as fac, prod, comb
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from stress import check, per, channels, gram

def audit():
    for path in ['stress.py','verify.py','five.py','beta.py']:
        for node in ast.walk(ast.parse(Path(path).read_text())):
            if isinstance(node, ast.Constant):
                check(type(node.value) in (int, str, bool, type(None)))
            if isinstance(node, ast.Name):
                check(node.id not in ('eval','exec','float','complex'))
            check(not isinstance(node, ast.Div))
            if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Pow):
                if isinstance(node.right,ast.UnaryOp) and isinstance(node.right.op,ast.USub):
                    check(isinstance(node.left,(ast.Name,ast.BinOp,ast.Call)))

@lru_cache(None)
def H(n):
    return sum((F(1,j) for j in range(1,n+1)),F(0))

def atanhlog(x):
    check(1<=x<=2)
    t=(x-1)*(x+1)**-1
    lo=2*sum(t**j*F(1,j) for j in range(1,42,2))
    return lo,lo+2*t**43*F(1,43)*(1-t*t)**-1

@lru_cache(None)
def log(x):
    x=F(x)
    check(x>0)
    if x<1:
        a,b=log(x**-1)
        return -b,-a
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<1<<k:
        k-=1
    y=x*F(1,1<<k)
    grid=2**80
    j=y*grid//1
    a,b=atanhlog(F(2))
    return k*a+atanhlog(F(j,grid))[0],k*b+atanhlog(F(j+1,grid))[1]

def lower(x):
    return log(x)[0]
def upper(x):
    return log(x)[1]

def add(*ps):
    return [sum((p[i] for p in ps if i<len(p)),F(0)) for i in range(max(map(len,ps)))]
def mul(*ps):
    a=[F(1)]
    for p in ps:
        n=[F(0)]*(len(a)+len(p)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(p):
                n[i+j]+=x*y
        a=n
    return a

W=F(49,50)
A=F(403,1000)
B=F(608214,10**6)
c=F(491,1000)
lam=F(1469,1000)
def convex():
    # y=W+v, v>=0. Clear (1+y)^4 (1+y+y^2) (2+y)^3 (A y+3 B W)^2.
    y=[W,F(1)]
    h=add(y,[1])
    p=add(h,mul(y,y))
    j=add(h,[1])
    d=add(mul([A],y),[3*B*W])
    # e^-v <= 1/(1+v), so the lower Phi'' numerator is
    # y^2*((y+2)*(y+1)^2 + y*(y+1)).
    a=mul([3],y,y,add(mul(j,h,h),mul(y,h)),j,j,j,d,d)
    g=add(mul([2],j,j),mul([F(2,3)],y,y))
    u=add(mul(h,h,g),mul([-1],add([1],mul([2],y)),j,j,j))
    b=mul([3*W],u,h,h,p,d,d)
    m=mul([-3*B*W*A],y,h,h,h,h,p,j,j,j)
    poly=add(a,b,m)
    while not poly[-1]:
        poly.pop()
    check(min(poly)>0)
    print('convex numerator degree, floor minimum x10^6',len(poly)-1,min(poly)*10**6//1)

def tangent(t):
    # Evaluate 3L-log6 and 3 dL/dlog(t) from both sides.
    y=W*t
    v=(y*(1+y))**-1
    check(0<v<1)
    n=64
    gl=H(n)-upper(n)-F(1,2*n)
    gu=H(n)-lower(n)-F(1,2*n)+F(1,12*n*n)
    el=sum((-v)**j*F(1,fac(j)) for j in range(16))
    eu=el+v**16*F(1,fac(16))
    s=sum((-v)**j*F(1,j*fac(j)) for j in range(1,16))
    ll=-gu-upper(v)-s-v**16*F(1,16*fac(16))
    lu=-gl-lower(v)-s
    L=3*(-upper(1+y)+y*(1-eu)+ll-W+lower(1+y)*F(1,t))-upper(6)
    U=3*(-lower(1+y)+y*(1-el)+lu-W+upper(1+y)*F(1,t))-lower(6)
    dl=3*(y*y*(1+y)**-1-y**3*(1+y)**-2*eu+W*((1+y)**-1-upper(1+y)*y**-1))
    du=3*(y*y*(1+y)**-1-y**3*(1+y)**-2*el+W*((1+y)**-1-lower(1+y)*y**-1))
    check(dl<=du and L<=U)
    print('tangent',t,'lower intercept and slope interval x10^6 floored',L*10**6//1,dl*10**6//1,du*10**6//1)
    return L,dl,du

def slope():
    convex()
    for k in range(1,32):
        check((A*k+B)**k>=fac(k))
    check(1+lower(A)>(1+upper(32)*F(1,2))*F(1,32))
    check(B>0 and 2*A+B>2*A)
    for t,ends in [(6,[6,F(15,2)]),(9,[F(15,2),9])]:
        val,dl,du=tangent(t)
        check(dl>lam)
        kl=A*t*(A*t+3*B)**-1
        if t==6:
            check(du-lam<kl)
        else:
            check(dl-lam>kl)
        for x in ends:
            z={6:F(0),F(15,2):F(353554,10**6),9:F(1)}[x]
            check(z**2>=(x*F(1,3)-2)**3)
            gap=val+(dl if x>=t else du)*lower(x*F(1,t))-lam*upper(x*c*F(1,3))-upper(B+2*A+A*z)
            print('rank slope',c,'tangent',t,'point',x,'log slack x10^6 floored',gap*10**6//1)
            check(gap>F(1,20000))

def private_examples():
    # 3I-J is the Gram matrix of cyclic differences.
    R=gram([[1,-1,0],[0,1,-1],[-1,0,1]])
    J=gram([[1],[1],[1]])
    I3=[[R[i][j]+J[i][j] for j in range(3)] for i in range(3)]
    x=channels(R,3)
    y=channels(I3,3)
    check(x[:4]==(12,12,12,16) and y[:4]==(27,27,27,27))
    check(y[3]-x[3]==11 and y[0]-x[0]==15)
    for b in range(1,5):
        T=[[R[i%3][j%3] if i//3==j//3 else 0 for i in range(3*b)] for j in range(3*b)]
        check(channels(T,3)[:4]==(12**b,12**b,12**b,16**b))
    print('private diagonal increments and 3I-J direct sums passed')

def asymptotic():
    # b>=exp(30), r=floor((b^2 log b)^(1/3)/2).
    check(upper(32)<5 and upper(30)<4)
    check(F(1,2)*(1+4*F(1,30))<1)
    # r/b <= exp(-8), H_h/b <=(1+log b)/b
    check(2**8>200 and upper(2)<1)
    check((1+30)*F(1,2**30)<F(1,1000))
    gu=H(64)-lower(64)-F(1,128)+F(1,12*64**2)
    slack=lower(F(27*8*3,2*6)*A**-1)-2-3*gu-F(3,16)-F(2,200)-3*B*A**-1*F(1,1000)
    check(slack>F(9,10))
    gl=H(64)-upper(64)-F(1,128)
    check(3*upper(F(8368,10000))<lower(9)-1-3*gu)
    check(3*lower(F(8369,10000))>upper(9)-1-3*gl)
    check(3*upper(F(9579,10000))<lower(F(27,2))-1-3*gu)
    check(3*lower(F(9580,10000))>upper(F(27,2))-1-3*gl)
    check(gl-upper(upper(4))>F(1,5))
    print("quadratic-charge constant in (9579/10000,9580/10000), endpoint coefficient > 1/5")
    print('single-root constant in (8368/10000,8369/10000), explicit slack x10^6',slack*10**6//1)
    for b,k in [(480,20),(2160,60)]:
        m=b//k-12
        r=12*k+m
        n=3*b
        check(b==12*k+m*k)
        # Even the simplified bound for each one-axis conditional expectation.
        loss=upper(F(fac(n+r-1),fac(r-1)*6**b*fac(k)**m))-n*H(r-1)+3*k*H(r-1)+F(n,r-1)
        print('one-root upper certificate',b,r,'log gap below',loss//1+1)
        check(loss<-40)

def smoothed():
    # Normalize the cubic Fock norm to one. The coherent model has |F|^2=t^3/6.
    for r,b,ratio,target in [(6,8,F(1),5),(6,9,F(2,3),22)]:
        n=3*b
        a=ratio*F(1,prod(range(r+n-3,r+n)))
        cost=sum(comb(b,k)*a**k*F(fac(r-1),fac(r+n-3*k-1)) for k in range(b+1))
        grid=2048
        # Left endpoint lower sum of an increasing function, rounded down on a fixed log grid.
        lg=sum(((grid-i)**(r-1)-(grid-i-1)**(r-1))*(lower(a+F(i**3,6*grid**3))*10**9//1) for i in range(grid))
        val=b*F(lg,grid**(r-1)*10**9)-upper(cost)
        check(val>upper(target))
        cap={8:F(53,100),9:F(49,50)}[b]
        check((1+F(83,200)*cap)**b<=target)
        print('uniform smoothed ratio exceeds',target,'at',r,b,'log bound x10^6',val*10**6//1)

def paired():
    from itertools import permutations
    from math import isqrt
    # Integrate the beta CDF term by term at c=1. The j=n term
    # contributes log(2) minus the finite geometric-series integral.
    n=13
    off=sum(comb(n,j)*sum(comb(n-j-1,k)*(-1)**k*F(1,(j+k)*2**(j+k))
            for k in range(n-j)) for j in range(7,n))-sum(F(1,i*2**i) for i in range(1,n))
    check(off==-F(29087,61440) and lower(2)+off>F(21,100))
    print('paired competing-axis bonus J(7,7,1) exceeds 21/100')
    for b in [8,9]:
        ids=[i for i in range(6) for _ in range(1+(i<b-6))]
        n=3*b
        m=n-12
        coeff=[0]*(b+1)
        for p in permutations(range(b)):
            coeff[sum(ids[i]!=ids[j] for i,j in enumerate(p))]+=1
        check(coeff[0]==2**(b-6) and sum(coeff)==fac(b))
        Z=6**b*coeff[0]
        # Direct conditional log sum for two marked coordinates, then optimized beta tilt.
        k=[3*ids.count(i) for i in range(6)]
        check(k[0]==k[1]==6 and sum(k[2:])==m)
        P=prod(fac(v) for v in k)
        check(P==Z*10**(b-6))
        y=upper(F(fac(n+5),fac(5)*Z))-n*H(5)
        def free(u):
            return y+u*(H(5)+upper(F(u,n)))+(n-u)*(F(1,5)+upper(F(n-u,n)))
        v=F(sum(j*j for j in k),n)
        check(free(v)<(-F(29,20) if b==8 else -F(1,5)))
        if b==8:
            check(max(free(j) for j in k)<-F(6,25))
        def cost(e):
            z2=(4*e*(1-e))**3
            z=F(isqrt(z2*10**16//1)+1,10**8)
            check(z*z>=z2)
            return upper(6**b*sum(a*z**i for i,a in enumerate(coeff)))-n*lower(1-e)
        base=lower(F(fac(6)**2*fac(3+m),fac(3)))-m*H(3)
        gap=base-cost(F(1,20))
        e={8:F(1,10),9:F(1,8)}[b]
        full=lower(P)-cost(e)
        check(gap>F(1,25) and full>F(1,10))
        print('paired b',b,'mismatch counts',coeff,'log gaps x10^6 center, pair, six axes',
              (base-upper(Z))*10**6//1,gap*10**6//1,full*10**6//1)

if __name__=='__main__':
    import beta
    import five
    audit()
    private_examples()
    slope()
    asymptotic()
    paired()
    smoothed()
    beta.replay()
    five.verify(lower,upper)
    print('PASS')
