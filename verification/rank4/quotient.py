from itertools import permutations,combinations
from math import isqrt,prod,factorial as fac
from fractions import Fraction as F
import arith_w40 as ar
from blocks_w40 import exp_pos_lo_int
def box(m,K=128):
    edges=list(combinations(range(4),2))
    match=[(0,5),(1,4),(2,3)]
    def edge(x,y):
        return edges.index(tuple(sorted((x,y))))
    terms={}
    for p in permutations(range(4)):
        k=tuple(min(j,5-j) for j in (edge(p[0],p[i]) for i in (1,2,3)))
        terms.setdefault(k,[]).append(tuple(edge(i,j) for i,j in enumerate(p) if i!=j))
    assert len(terms)==6 and all(len(t)==4 for t in terms.values())
    a=F(m,2)
    c=F(4*m-F(4,5),16)
    const=ar.loglo(F(ar.R4(4*m),fac(m)**4))
    coef=F(2*(a*(1+ar.loglo(F(4*c,a)))-c),3*K)
    S=10**6
    E=[exp_pos_lo_int((const+coef*i)*S//1) for i in range(6*K+1)]
    G=[S+S*m*i**m//K**m for i in range(K+1)]
    W=[isqrt((S*S*i**m-1)//K**m)+1 if i else 0 for i in range(K+1)]
    count=[0]*4
    def rec(l,h,depth=0):
        count[0]+=1
        # 01 largest. 02 largest other touching it. Then 03,12 still unordered.
        if 3*W[h[0]]<=S:
            assert 14*9**2+56*9+21<=4*9**3
            count[1]+=1
            return
        if h[0]<max(l) or h[1]<max(l[2:5]):
            count[1]+=1
            return
        # W is x^(m/2). Identity term has value S^4.
        u=[W[k] for k in h]
        goal=sum(sum(prod(u[j] for j in t)*S**(4-len(t)) for t in terms[k])**2 for k in terms)
        g=max(G[l[i]]*G[l[j]] for i,j in match)
        if g*g*S**4>=goal:
            count[2]+=1
            return
        if E[sum(l)]**2*S**6>=goal:
            count[3]+=1
            return
        i=max(range(6),key=lambda j:(h[j]-l[j])*(12 if j==0 else 10))
        if l[i]+1>=h[i]:raise ValueError((m,l,h))
        v=(l[i]+h[i])//2
        rec(l,h[:i]+[v]+h[i+1:],depth+1)
        rec(l[:i]+[v]+l[i+1:],h,depth+1)
    rec([0]*6,[K]*6)
    return count
if __name__=='__main__':
    for m in (2,3):print(m,box(m))
