"""Compare the formula defined in Lean as printedR (copied here by hand) with the series (5)-(8) of Zhang and Britton,
arXiv:2110.07220v3, whose inner sum runs up to ceil(k/2). This is a numerical comparison at 72 points, not a proof."""
import sys
from math import sqrt, ceil, isfinite
def uu(b,g,d): return 2*d/(g+d-b+sqrt((b+g+d)**2-4*b*g))
def printed_lean(B,g,d,p):
    b=B*p; N=(b+g+d)*uu(b,g,d)/d; mu=1+b/(b+g)*N
    return 1-1/mu+B*(1-p)*uu(b,g,d)/d/mu
def printed_series(B,g,d,p,K=4000):  # returns the printed number and P(N>1)
    b=B*p; x=b/(b+g); y=1-x; s=(b+g)/(b+g+d); N=1.0; c=0.0; pk=1.0; t=x  # t_j = C(2j-1,j)/(2j-1) x^(j-1) y^j
    j=0; term=None; tail1=None
    for k in range(1,K):
        m=ceil(k/2)
        while j<m:
            j+=1
            term = y if j==1 else term*(2*(2*j-3))/(j)*x*y
            c+=term
        pk*=s; N+=(1-c)*pk
        if k==1: tail1=(1-c)*pk
        if pk<1e-18: break
    mu=1+b/(b+g)*N; Rc=N*B*(1-p)/(b+g+d)
    return (mu-1+Rc)/mu, tail1
if __name__=="__main__":
    diffs=[]; tails=[]
    for B in (1,3,.75):
        for g in (.05,.25,1):
            for d in (.25,1):
                for p in (.001,.3,.7,.99):
                    a,(b,t)=printed_lean(B,g,d,p),printed_series(B,g,d,p); diffs.append(abs(a-b)); tails.append(abs(t-B*p/(B*p+g+d)))
    ok=len(diffs)==72 and all(isfinite(x) for x in diffs+tails); worst=max(diffs)
    print("P(N>1) against b/(b+gamma+delta), max difference:",max(tails))
    print("max difference, Lean definition vs series (5)-(8):",worst)
    print([round(printed_lean(1,1,1,p),4) for p in (.001,.3,.99)])
    if not (ok and worst<1e-9 and max(tails)<1e-12): sys.exit('FAIL: the series and the formula disagree')
