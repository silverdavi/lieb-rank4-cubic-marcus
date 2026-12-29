"""Finite terminal checks. Every ratio is an upper bound using unit Gram inputs."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial as fac, gcd, prod
import arith_w40 as ar
A=F(117,200)
B=F(83,200)

def types(a):
    for m in range(2,a+1):
        if a%m:continue
        t=a//m
        if m==2 and not 3<=t<=7:continue
        if m==3 and not 3<=t<=5:continue
        if m==4 or (t>6 and m>2):continue
        if m>=5:yield -m
        if m>=10 and t==1:continue
        yield m

def p(m):
    if m<=4:return fac(m)
    return (20,120,168,1344,1512,1440,7920,95040,5616,8192,20160,322560)[m-5]

def cases(n,lo=5):
    if n==0:
        yield ()
    for a in range(lo,n+1):
        for m in types(a):
            for row in cases(n-a,a):
                if not row or (a,m)<=row[0]:
                    yield ((a,m),)+row

def bound(r):
    occ=Counter()
    order=1
    for a,m in r:
        t=a//abs(m)
        order*=fac(t)
        if m<0:occ[-m]+=t
        else:order*=p(m)**t
    order*=prod(fac(m)**(k//2) for m,k in occ.items())
    # A single cyclic link suffices for removal. No divisor when using the marked estimate.
    div=max([4]+[{5:20,6:60,7:16,8:24,9:14}[a] for a,m in r if a==m])
    return F(order,1 if occ else div)

def cases_prim(a):
    # Projection order, order of the supported kernel, minimum quotient, required divisor, prime support.
    return {5:[(20,1,10,5,10)],6:[(120,1,60,60,30)],7:[(168,1,168,168,42),(42,1,14,7,42)],
            8:[(1344,8,168,168,42),(336,1,168,168,42),(168,8,7,7,42)],
            9:[(1512,1,504,504,42),(432,72,6,1,6)]}[a]
def param(a,m):
    if a==m:return cases_prim(a)
    if a==-m:return [(fac(a),1,fac(a)//2,fac(a)//2,fac(a))]
    if m<0:
        assert a==-2*m
        return [(2*fac(-m),2*fac(-m)//6,6,1,fac(-m))]
    g=fac(a//m)*p(m)**(a//m)
    return [(g,g//6,6,1,fac(a//m)*fac(m))]

def pairs(r):
    for (g,N,q,c,p1),(h,M,s,d,p2) in product(*(param(a,m) for a,m in r)):
        if p1**32%d or p2**32%c:continue
        l=c*d//gcd(c,d)
        k=(max(s,q)+l-1)//l*l
        if min(g,h)<k:continue
        yield g,h,N,M,k,min(g*M,h*N,g*h//k)

def graph(curves):
    # Sum over any partial matching between two permutation sets, total b.
    for b in range(10,33):
        R=ar.R4(b)
        # On each 1/40 interval maximize the log ratio by its derivative.
        for j in range(30):
            g=curves[b][j] if b in curves else b-F(4,5)
            x=F(b,2*g)-F(A,B*b)-F(1,4)
            s=min(F(j+1,40),max(F(j,40),x))
            assert F(b,2)*ar.loghi(A+B*b*(F(1,4)+s))<ar.loglo(R)+g*s,(b,j)

def wr(b,r):
    (a,m),(d,l)=r
    t,u=a//m,d//l
    g,h=fac(m)**t*fac(t),fac(l)**u*fac(u)
    # S = sum of the (m^2 or l^2)-weighted affine row bounds.
    S=A*(m*a+l*d)+B*F(b*b,4)
    assert (t+u)*B*b*b <= 2*S*(b-F(4,5))
    upper=F(g*h,36)*fac(m)**t*fac(l)**u*F(S,(t+u)*m*m)**t*F(S,(t+u)*l*l)**u
    return F(upper,ar.R4(b)**2)

def links(r,v,w):
    # q=|Q|, i,j the actual projection indices in the two wreath products.
    (a,m),(d,l)=r
    g,h=fac(m)**(a//m)*fac(a//m),fac(l)**(d//l)*fac(d//l)
    rows=[]
    for q in range(6,gcd(g,h)+1):
        if gcd(g,h)%q: continue
        for i in range(1,int(6*v//q)+1):
            for j in range(1,int(6*v//(q*i))+1):
                if g%(i*q) or h%(j*q):continue
                if q*q*i*j>36*w:continue
                rows.append((q,i,j))
    return rows

def finer(b,r,z,v,record):
    (a,m),(d,l)=r
    g,h,N,M,k,order=z
    R=ar.R4(b)
    if a==5 and m in (-5,5):
        assert (d,l) in [(10,2),(12,2),(14,2),(12,6)] and v<2
        if (d,l)==(10,2):
            assert h*F(5,4)*F(1,2)**2<R
            assert 2*b*b<=9*100*F(1,2) and 9<=b-F(4,5)
        return "faithful five"
    if r==((8,8),(8,8)):
        assert g==h==1344 and v<2 and 10752*ar.Fnk(8,3,F(1,2))<R
        return "affine eight"
    if d==l==9:
        assert (a,m) in [(6,2),(8,2),(9,3)] and h==432 and v<2
        # A proper affine subgroup saves a factor two. For full affine, use 2-transitivity.
        z0=F(2,5)
        if a==6:
            x=F(b*b-a*a,4*81)
            assert order*ar.Fnk(9,2,x)<R
        else:
            x=F(b*b*F(1,4)-a*a*z0,81)
            assert order*max(z0,ar.Fnk(9,2,x))<R
        assert 2*b*b<=81*x*(b-F(4,5))
        return "affine nine"
    if (d,l) in [(12,6),(16,8)]:
        if d==16:
            assert (a,m)==(6,2) and v<2
        else:
            assert (a,m) in [(6,2),(8,2),(9,3),(10,2)] and v<3
            if a!=6:assert v<2
        return "two primitive blocks"
    assert m in (2,3) and l in (2,3),r
    w=wr(b,r)
    if w<1:return "wreath Cauchy"
    if d==10:
        assert (a,m) in [(6,2),(9,3)] and v<6
        return "five pairs"
    rows=links(r,v,w)
    record[r]=rows
    return "small links"

def run(curves):
    graph(curves)
    c=Counter()
    totals=Counter()
    record={}
    for b in range(10,33):
        for r in cases(b):
            if len(r)<2:continue
            totals[b]+=1
            assert sum(a for a,m in r)==b and b-F(4,5)>=4
            f=F(b*b,4*sum(a*a for a,m in r))
            R=ar.R4(b)
            if bound(r)*f<R:
                c['joint order']+=1
                continue
            if len(r)>2:
                assert len(r)==3 and r[0]==r[1] and r[0][0]==-r[0][1],r
                a,m=r[2]
                assert m>0 and p(m)**(a//m)*fac(a//m)<(fac(r[0][0])//2)**2
                c['repeated marked']+=1
                continue
            for a,m in r:
                if m<0 and a!=-m:
                    assert a==-2*m
                    d,l=r[1-r.index((a,m))]
                    assert l>0 and p(l)**(d//l)*fac(d//l)<(fac(-m)//2)**2
            zlist=list(pairs(r))
            if not zlist:c['quotient order']+=1
            for z in zlist:
                v=F(z[-1]*f,R)
                if v<1:c['refined order']+=1
                elif z[2]==z[3]==1:c['graph']+=1
                else:c[finer(b,r,z,v,record)]+=1
    assert sorted(totals)==list(range(10,33))
    print("terminal configurations",sum(totals.values()),dict(totals))
    print("ledger",dict(c))
    for r,rows in record.items():
        print(r,rows)
    return record
if __name__=='__main__':
    cs,_=ar.verify_gquad_tables(ar.parse_strict_json(open('gquad_wits.json').read()))
    run(cs)
