"""Integer interval proof for five normalized block permanents."""
from itertools import permutations
from math import isqrt
from fractions import Fraction as F
from stress import check, per

E=((0,1),(0,2),(0,3),(1,2),(1,3),(0,4),(1,4),(2,3),(2,4),(3,4))
X={pair:i for i,edge in enumerate(E) for pair in [edge,edge[::-1]]}
opposite=tuple(tuple(j for j,f in enumerate(E) if not set(e)&set(f)) for e in E)
inc=tuple(tuple(i for i,e in enumerate(E) if j in e) for j in range(5))
D=2048
H=10**6
D2=D*D
D3=D**3
D4=D**4
D5=D**5

def terms():
    forms=[[],[],[],[],[],[]]
    for pi in permutations(range(5)):
        term=tuple(sorted(X[i,j] for i,j in enumerate(pi) if i!=j))
        forms[len(term)].append(term)
    check(list(map(len,forms))==[1,0,10,20,45,44])
    for k in (3,5):
        for t in set(forms[k]):
            check(forms[k].count(t)==2)
    return [sorted(set(forms[k])) if k in (3,5) else forms[k] for k in range(6)]
_,_,pairs,tris,quads,pents=terms()
def value(w):
    return D5+D3*sum(t*t for t in w)+2*D2*sum(w[i]*w[j]*w[k] for i,j,k in tris)+D*sum(w[i]*w[j]*w[k]*w[l] for i,j,k,l in quads)+2*sum(w[i]*w[j]*w[k]*w[l]*w[m] for i,j,k,l,m in pents)

def powers():
    out=[]
    for i in range(D+1):
        x=i*i*H**3
        l,r=0,H+1
        while r-l>1:
            v=(l+r)//2
            if v**3*D2<=x:
                l=v
            else:
                r=v
        check(l**3*D2<=x<(l+1)**3*D2)
        out.append(l)
    return out
q=powers()

def verify(lower,upper):
    from functools import lru_cache
    check(value([D]*10)==120*D5)
    # floor B[4,5] in the spherical log lower bound, with a=71/125.
    base=(lower(F(1,6**5)*F(6402373705728000,6))-15*F(11,6)-F(71,125)*F(25,4))*H//1
    from math import factorial
    check(6402373705728000==factorial(18))
    lg=[upper(F(i,256))*H//1+1 for i in range(256,513)]
    lg2=lg[256]
    def logupper(v):
        # v/D^5 >= 1. Round reduced mantissa upwards.
        k=v.bit_length()-D5.bit_length()
        z=D5<<k
        j=(256*v+z-1)//z
        return k*lg2+lg[j-256]
    @lru_cache(None)
    def row(k):
        # lower endpoint of a*V, on a 1/1024 grid, monotone through a*V < 3
        if k<=1536:
            return H*k//1024
        return H*(3-F(k,1024)+3*lower(F(k,1536)))//1
    def sphere(l):
        p=[q[i] for i in l]
        return base+sum(row((H+p[i]+p[j]+p[k]+p[m])*71*1024//(125*H)) for i,j,k,m in inc)
    check(5*F(71,125)<3)
    # Maximum edge at most 1/12.
    check(1+F(2,12)<=F(7,5) and 3+F(44,15*12)<=F(49,15))
    # Check the alternating matching charges on all 120 permutations.
    from collections import Counter
    weights=Counter()
    for pi in permutations(range(5)):
        left=set(range(5))
        charge={():F(1)}
        while left:
            cyc=[]
            j=min(left)
            while j in left:
                left.remove(j)
                cyc.append(j)
                j=pi[j]
            n=len(cyc)
            if n==1:
                continue
            candidates=[tuple(X[cyc[t],cyc[(t+1)%n]] for t in [(k+2*j)%n for j in range(n//2)]) for k in range(n)]
            counts=Counter(e for v in candidates for e in v)
            check(n==2 or all(u==n//2 for u in counts.values()))
            new=Counter()
            for match,w in charge.items():
                for v in candidates:
                    new[tuple(sorted(match+v))]+=w*F(1,n)*(F(1,12) if n%2 else 1)
            charge=new
        weights.update(charge)
    check(weights[()]==1 and len(weights)==26)
    for k,v in weights.items():
        check(v==[1,1+F(2,12),3+F(44,180)][len(k)])
    counts=[0]*4
    todo=[([0]*10,[D]*10,0)]
    total=0
    depth=0
    while todo:
        l,u,t=todo.pop()
        depth=max(depth,t)
        total+=1
        # Orient 01 as largest, 02 largest touching 01, then lex on 3 and 4.
        u[1]=min(u[1],u[0])
        for i in range(2,7):
            u[i]=min(u[i],u[1])
        for i in range(7,10):
            u[i]=min(u[i],u[0])
        u[5]=min(u[5],u[2])
        l[2]=max(l[2],l[5])
        l[1]=max(l[1:7])
        l[0]=max(l)
        bad=any(v>w for v,w in zip(l,u))
        for i,j in ((2,5),(4,6),(7,8)):
            if u[i]<l[j]:
                bad=True
            if u[i]!=l[j]:
                break
        if bad:
            counts[0]+=1
            continue
        for _ in range(5):
            U=value(u)
            if total%101==1:
                check(U==per([[D if i==j else u[X[i,j]] for i in range(5)] for j in range(5)]))
            if u[0]*12<=D:
                break
            if sphere(l)>=logupper(U):
                break
            change=0
            for i,(j,k,m) in enumerate(opposite):
                mx=max(l[j],l[k],l[m])
                den=D*(D2+7*mx*mx)
                if U<=den*(D2+7*l[i]**2):
                    bad=True
                    break
                # least integer cap >= sqrt((U/den-D^2)/7)
                v=isqrt((U-den*D2-1)//(7*den))+1
                if v<u[i]:
                    change+=u[i]-v
                    u[i]=v
            if bad:
                counts[3]+=1
                break
            if change<=2:
                # Do not tighten further.
                break
        if bad:
            continue
        if u[0]*12<=D:
            counts[1]+=1
            continue
        if sphere(l)>=logupper(U):
            counts[2]+=1
            continue
        j=max(range(10),key=lambda i:(u[i]-l[i])*(17 if i==0 else 13 if i==1 else 10))
        check(u[j]-l[j]>=2)
        z=(l[j]+u[j])//2
        m=u.copy()
        m[j]=z
        h=l.copy()
        h[j]=z
        todo.append((l,m,t+1))
        todo.append((h,u,t+1))
    check(2*sum(counts)==total+1)
    print('rank 4 b=5 integer grid',D,'boxes',total,'depth',depth,'pruning',counts)
