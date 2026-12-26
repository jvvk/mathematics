from flint import arb,acb,ctx
from itertools import combinations_with_replacement
from collections import Counter
from math import factorial,prod
ctx.prec=110
weights={}
for line in open("integrals.txt"):
    n,h,j,k,f,l,r=map(int,line.split())
    t=arb(l,r-l)/10**27
    weights[n,h,j,k,f]=acb(0,t) if j*k%2 else acb(t)
def eliminate(n,h):
    # index zero denotes 1 and is suppressed
    P={}
    for tup in combinations_with_replacement(range(n),h):
        c=factorial(h)//prod(factorial(v) for v in Counter(tup).values())
        P[tuple(i for i in tup if i for _ in range(2))]=[acb(c)]*5
    for j in range(n-1,0,-1):
        Q={}
        W=[[weights[n,h,j,k,f if j%2 else 0] for f in range(5)] for k in range(2*h+1)]
        for indices,C in P.items():
            # replace x_j by t and all other x_i by x_i+t*x_{j-i}
            top=indices.count(j)
            parts=[((),top)]
            for i in indices[:len(indices)-top]:
                parts=[(p+(i,),k) for p,k in parts]+[(p+(j-i,),k+1) for p,k in parts]
            for (p,k),count in Counter((tuple(sorted(p)),k) for p,k in parts).items():
                if p not in Q:Q[p]=[acb(0)]*5
                acc=Q[p]
                for f,w in enumerate(W[k]):
                    acc[f]+=C[f]*w*count
        P=Q
    assert list(P)==[()]
    return P[()]
if __name__=='__main__':
    out=open("reverse.txt","w")
    for n in range(18,22):
        for h in range(4):
            for f,z in enumerate(eliminate(n,h)):
                assert z.imag.contains(0)
                t=z.real*10**24
                l=int(t.lower().floor().unique_fmpz())
                r=int(t.upper().ceil().unique_fmpz())
                print(n,f,h,l,r,file=out,flush=True)
            print(n,h,"done",flush=True)
