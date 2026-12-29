"""Integer and rational checks for the Wave 42 reductions. Run without -O."""
import ast
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial as fac, prod
import arith_w40 as ar
import blocks_w40 as boxes

def check(code):
    if not code:
        raise ValueError("certificate failure")

def audit():
    check(__debug__)
    for name in ("verify.py","arith_w40.py","blocks_w40.py","checks.py","ledger.py","quotient.py"):
        for node in ast.walk(ast.parse(Path(name).read_text())):
            if isinstance(node,ast.Constant):
                check(type(node.value) in (int,str,bool,type(None)))
            check(not isinstance(node,ast.Div))
            if isinstance(node,ast.Name):
                check(node.id not in ("float","complex","eval","exec"))
            if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Pow):
                check(not isinstance(node.right,ast.UnaryOp))

def rank(rows,p):
    a=[list(x) for x in rows]
    r=0
    for j in range(len(a[0])):
        i=next((i for i in range(r,len(a)) if a[i][j]%p),None)
        if i is None:
            continue
        a[r],a[i]=a[i],a[r]
        for i in range(r+1,len(a)):
            a[i]=[(a[r][j]*v-a[i][j]*u)%p for u,v in zip(a[r],a[i])]
        r+=1
    return r

def modules():
    # Characteristic p cyclic submodules. Any submodule is cyclic since p does not divide b.
    for b,p,dims in [(5,2,[0,1,4,5]),(5,3,[0,1,4,5]),(7,2,[0,1,3,4,6,7])]:
        seen=set()
        for x in product(range(p),repeat=b):
            a=[x[j:]+x[:j] for j in range(b)]
            d=rank(a,p)
            seen.add(d)
            if d==1:
                check(len(set(x))==1)
            if d==b-1:
                check(sum(x)%p==0)
        check(sorted(seen)==dims)
        print("cycle",b,"field",p,"dimensions",sorted(seen))
    # Nonconstant binary vector on the 5 moved points generates the even subspace in differences.
    for x in product(range(2),repeat=5):
        if len(set(x))>1:
            check(rank([[a^b for a,b in zip(x,x[j:]+x[:j])] for j in range(1,5)],2)==4)

def matching():
    # Square of the product bound on two, three and four vertices.
    for t in [2,3,4]:
        counts=[0]*(1+t//2)
        for pi in permutations(range(t)):
            seen=set()
            s=0
            for i in range(t):
                l=0
                while i not in seen:
                    seen.add(i)
                    l+=1
                    i=pi[i]
                s+=l//2
            counts[s]+=1
        for j,count in enumerate(counts):
            from math import comb
            check(count<=comb(t//2,j)*8**j)
        print("squared matching",t,counts)

def controls():
    ar.verify_c4_moments()
    gw=ar.parse_strict_json(Path("gquad_wits.json").read_text())
    curves,env=ar.verify_gquad_tables(gw)
    check(boxes._run_box_tangent(4,3,env,K=64,custom_floor=F(2),diag_floor=F(0))==dict(boxes=47,depth=8))
    print("three fours",47)
    for b in range(1,33):
        check((F(117,200)+F(83,200)*b)**b>=fac(b))
    # Fixed mesh and a fresh lower estimate on each interval. No monotonicity across boundaries needed.
    for b,cap,d in [(6,F(9,8),1),(7,F(3,2),4),(7,F(1),0)]:
        check(cap**b>=2**d)
        worst=F(0)
        n=2*b
        for j in range(300):
            s=F(j,400)
            u=F(1,4)+s+F(1,400)
            cost=(F(117,200)*cap+F(83,200)*n*u)**b
            g=curves[n][j//10]
            lb=ar.R4(n)*F(boxes.exp_pos_lo_int(int(g*s*boxes.S)),boxes.S)
            worst=max(worst,F(cost,lb))
        print("binary",b,"projection",d,"ratio upper ppm",int(worst*10**6)+1)
        check(worst<1)
    return curves,env

def triples():
    c=F(7,2)
    check(27*F(1,4)<=c*c)
    # For y >= 1/4, 3 y^(3/2)+1/2-cy is convex.
    check(F(3,8)+F(1,2)<=c*F(1,4) and 3+F(1,2)<=c)
    # Nontrivial C3 diagonal. u=|abc|^(2/3).
    u=F(3,8)
    check(u**3<=F(1,16) and (3*u-1)>=0)
    # F(u)=4x^2+x+1/4-3u^3 at x=(3u-1)/2.
    x=F(3*u-1,2)
    check(4*x*x+x+F(1,4)>3*u**3)
    check(all(18*t-F(9,2)-9*t*t>0 for t in (u,F(1))))
    check(27*F(3,7)<=c*c and F(3,7)*c>=F(3,2))
    base=3*F(117,200)+F(83,200)*5*c*F(1,4)
    slope=F(83,200)*5*c
    R=ar.R4(15)
    check(2*base**5<R and 5*slope<=F(71,5)*base)
    check(32*120<4*R and 4<=F(71,5))
    check(120<R)
    print("cubic scale bound",str(2*base**5),"R4(15) floor",int(R),"ratio upper ppm",int(F(2*base**5*10**6,R))+1)

if __name__=="__main__":
    audit()
    modules()
    matching()
    triples()
    curves,env=controls()
    import checks,ledger,quotient
    checks.cubic4()
    checks.eight(curves)
    checks.finish(ledger.run(curves))
    print("fidelity floor",boxes.verify_fidelity_floor_44())
    for t,floor in [(4,F(224,100)),(5,F(3)),(6,F(29,5))]:
        print("four-letter blocks",t,boxes._run_box_tangent(4,t,env,K=64,custom_floor=floor,diag_floor=F(0)))
    for m,num in [(2,222901),(3,5737)]:
        counts=quotient.box(m)
        check(counts[0]==num and sum(counts[1:])*2==num+1)
        print("coset cover",m,counts)
    linear={n:[(F(0),min(row))] for n,row in curves.items()}
    out=boxes._run_box_linear(5,5,linear[25],K=128)
    check(out["boxes"]==34230)
    print("five blocks of five",out)
    print("PASS")
