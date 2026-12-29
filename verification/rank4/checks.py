"""The residual quotient orders and four-triple inequalities."""
from fractions import Fraction as F
from collections import Counter
import arith_w40 as ar
from ledger import A,B

def cubic4():
    R=ar.R4(12)
    assert 144<4*R
    assert F(5,18)**3<=F(1,36)
    # 4x^2+2x/3+1/9-3u^3 at x=(3u-1)/2
    for u in (F(0),F(1,3),F(1,2),F(1)):
        x=F(3*u-1,2)
        assert 4*x*x+F(2*x,3)+F(1,9)-3*u**3==(u-F(1,3))**2*(7-3*u)
    assert F(4,3)**2*F(5,2)**3>=27
    w=F(4,3)*(1+B*F(5,2)*F(2,3))
    assert 2*w**4<R and 4*F(4,3)*B*10<=w*F(56,5)
    # Sign cosets with independent restrictions on any 3 coordinates.
    assert F(5,4)*(F(1,4)+F(1,3))<=1
    assert F(7,3)+3*F(25,18)<=F(25,3)
    print("four triples, twice the nonzero sector upper ppm",int(F(2*w**4*10**6,R))+1)

def finish(rows):
    labels=Counter()
    for ((a,m),(d,l)),triples in rows.items():
        assert (m,a//m) in ((2,3),(2,4),(3,3))
        assert (l,d//l) in ((2,3),(2,4),(3,3),(3,4))
        for q,i,j in triples:
            if q==6 and j==4:
                assert (a,m,d,l,i)==(6,2,9,3,1)
                R=ar.R4(15)
                assert 2592*F(3,2)*F(1,2)**2<R
                assert 2592*(A+B*3*F(7,16))**3<6*R
                assert 3*4<=F(71,5)
                labels["index four"]+=1
            elif q==6:
                assert j<=3 and (i<=3 or (i==4 and m==2))
                if m==3:assert i<=3
                if (l,d//l)==(3,4):assert j<=2
                labels["S3 top"]+=1
            elif q==12:
                assert a//m==d//l==3 and max(i,j)<=2 and min(i,j)==1
                labels["order twelve"]+=1
            elif q in (8,16):
                assert a//m==3 or (a//m==4 and i==1)
                assert m==2 or i<=2
                labels["2-group"]+=1
            elif q==9:
                assert i==j==1 and m==l==3
                labels["3-group"]+=1
            else:raise ValueError((q,i,j))
    assert len(rows)==7
    print("small quotient checks",dict(labels))

def eight(curves):
    n=16
    c=F(9,1000)
    D=(n+3)*c+(1-c)**(n+3)
    J=n*(3*c-F(3,2)*c*c+F(c**3,3)-ar.loghi(D))
    g=n*(1-c)**4-F(4,5)
    R=ar.loglo(ar.R4(n))
    assert D>1 and J>0 and g>0
    # The cutoff line is used through s=1/50. After that use the original quadratic witnesses.
    gaps=[]
    for j in range(-1,30):
        h=g if j<0 else curves[n][j]
        left=F(0) if j<0 else max(F(j,40),F(1,50))
        right=F(1,50) if j<0 else F(j+1,40)
        y=min(right,max(left,F(8,h)-F(A,8*B)-F(1,4)))
        gap=R+(J if j<0 else 0)+h*y-8*ar.loghi(2*(A+B*8*(F(1,4)+y)))
        gaps.append(gap)
    print("eight pairs log margins ppm",int(gaps[0]*10**6),int(min(gaps[1:])*10**6))
    assert min(gaps)>0
