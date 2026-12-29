"""Exact adversarial cases and controls, no external imports."""
from math import factorial as fac, prod
from fractions import Fraction as F

class Generator:
    def __init__(self, seed):
        self.state=seed
    def randint(self,a,b):
        self.state=(6364136223846793005*self.state+1442695040888963407)%(2**64)
        return a+((self.state>>18)%(b-a+1))

def check(p):
    if not p:
        raise ArithmeticError("stress failure")

def per(A):
    p={0:1}
    for row in A:
        z={}
        for m,v in p.items():
            for j,a in enumerate(row):
                bit=1<<j
                if a and not m&bit:
                    z[m|bit]=z.get(m|bit,0)+v*a
        p=z
    return p.get((1<<len(A))-1,0)

def sub(A,I,J):
    return [[A[i][j] for j in J] for i in I]

def channels(A,a):
    blocks=[range(k,k+a) for k in range(0,len(A),a)]
    M=[[per(sub(A,I,J)) for J in blocks] for I in blocks]
    W=[[per([[abs(x) for x in row] for row in sub(A,I,J)]) for J in blocks] for I in blocks]
    return per(A),per(M),per([[abs(x) for x in row] for row in M]),per(W),[row[i] for i,row in enumerate(M)],[row[i] for i,row in enumerate(W)]

def gram(X):
    return [[sum(a*b for a,b in zip(u,v)) for v in X] for u in X]

def lift():
    rng=Generator(17569)
    count=negative=up=down=strict=eq=0
    for a,b in [(1,4),(2,4),(3,2),(3,3),(4,2)]:
        for case in range(45):
            n=a*b
            r=case%5
            B=gram([[rng.randint(-2,2) for _ in range(r)] for _ in range(n)])
            A=[row[:] for row in B]
            for k in range(b):
                s=rng.randint(0,a)
                Q=gram([[rng.randint(-2,2) for _ in range(s)] for _ in range(a)])
                for i in range(a):
                    for j in range(a):
                        A[k*a+i][k*a+j]+=Q[i][j]
            x,y=channels(A,a),channels(B,a)
            D,H=([u-v for u,v in zip(x[h],y[h])] for h in [4,5])
            check(min(D)>=0)
            up+=sum(h>d for h,d in zip(H,D))
            down+=sum(h<d for h,d in zip(H,D))
            negative+=sum(h<0 for h in H)
            sums=[0]*4
            for m in range(1<<b):
                ids=[i for i in range(n) if m>>(i//a)&1]
                s=channels(sub(B,ids,ids),a)
                for k in range(4):
                    sums[k]+=s[k]*prod((H if k==3 else D)[j] for j in range(b) if not m>>j&1)
            check(x[0]>=sums[0] and list(x[1:4])==sums[1:])
            eq+=x[0]==sums[0]
            strict+=x[0]>sums[0]
            count+=1
    print('private perturbations',count,'strict/equal',strict,eq,'wreath delta greater/less/negative',up,down,negative)
    check(up and down and strict and eq)

def h(n):
    return sum(F(1,i) for i in range(1,n+1))

def l2(x):
    x=F(x)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x< F(2)**k:
        k-=1
    def series(y):
        t=(y-1)*(y+1)**-1
        check(F(0)<=t<=F(1,3))
        return sum(2*t**j*F(1,j) for j in range(1,51,2))
    return k*series(F(2))+series(F(x*F(2)**(96-k)//1,2**96))

def axis(counts):
    b=sum(counts)
    n,r=3*b,len(counts)
    T=6**b*prod(fac(k) for k in counts)
    P=prod(fac(3*k) for k in counts)
    base=l2(F(fac(r+n-1),fac(r-1)*T))-n*h(r-1)
    def best(k):
        t=F(3*k,n)
        return base+3*k*(h(r-1)+l2(t))+(n-3*k)*(F(1,r-1)+l2(1-t))
    # top two conditioned coordinates, with and without cost
    i,j=sorted(counts)[-2:]
    m=n-3*(i+j)
    two=l2(F(fac(3*i)*fac(3*j)*fac(r-3+m),fac(r-3)*T))-m*h(r-3)
    loose=base+n*h(r-1)+3*i*l2(F(3*i,n))+3*j*l2(F(3*j,n))+m*(l2(F(m,n))-h(r-3))
    print('axes r,b,max k',r,b,max(counts),'log gaps x1000 (uniform, best one free, best two fixed, two free, actual)',*[v*1000//1 for v in [base,max(best(k) for k in set(counts)),two,loose,l2(F(P,T))]])
    check(P>=T)
    if b>100:
        check(max(best(k) for k in set(counts))<-10)
for_test=[(4,5),(6,8),(6,9),(5,8),(6,10),(5,6),(5,7)]

def plus(x,y):
    return (x[0]+y[0],x[1]+y[1])
def times(x,y):
    return (x[0]*y[0]-x[1]*y[1],x[1]*y[0]+x[0]*y[1])
def conj(x):
    return x[0],-x[1]
zero=(0,0)
one=(1,0)

def gper(vectors):
    dp={0:one}
    for v in vectors:
        nxt={}
        for j,w in enumerate(vectors):
            a=zero
            for x,y in zip(v,w):
                a=plus(a,times(x,conj(y)))
            bit=1<<j
            for m,z in dp.items():
                if not m&bit:
                    nxt[m|bit]=plus(nxt.get(m|bit,zero),times(z,a))
        dp=nxt
    p,q=dp[(1<<len(vectors))-1]
    check(q==0 and p>=0)
    return p

def sectors(vectors,r,b):
    n=len(vectors[0])
    dp={(0,)*n:one}
    for v in vectors:
        nxt={}
        for j,y in enumerate(v):
            if y!=zero:
                for a,x in dp.items():
                    k=a[:j]+(a[j]+1,)+a[j+1:]
                    nxt[k]=plus(nxt.get(k,zero),times(x,y))
        dp=nxt
    sums=[0]*(1<<b)
    for a,(p,q) in dp.items():
        k=sum(1<<i for i in range(b) if not any(a[r+2*i:r+2*i+2]))
        sums[k]+=(p*p+q*q)*prod(map(fac,a))
    return sums

def complex_cases():
    rng=Generator(19118)
    counts=0
    for a,b in [(2,3),(3,2),(3,3)]:
        for trial in range(8):
            r=trial%3+1
            v=[[(rng.randint(-1,1),rng.randint(-1,1)) if j<r or (j-r)//2==i//a else zero for j in range(r+2*b)] for i in range(a*b)]
            u=[x[:r] for x in v]
            sums=sectors(v,r,b)
            check(sum(sums)==gper(v))
            d=[gper(v[i:i+a])-gper(u[i:i+a]) for i in range(0,a*b,a)]
            check(min(d)>=0)
            for m,x in enumerate(sums):
                y=gper([v for i,v in enumerate(u) if m>>(i//a)&1])*prod(e for j,e in enumerate(d) if not m>>j&1)
                check(x>=y and (m+1!=1<<b or x==y))
                counts+=1
    print('complex Gaussian-integer sector inequalities',counts)

if __name__=='__main__':
    lift()
    complex_cases()
    for r,b in for_test:
        axis([1+(i<b-r) for i in range(r)])
    for s,m in [(2,20),(3,60),(4,120),(5,180)]:
        axis([1]*(m*12)+[m]*(12*(s-1)))
