"""Independent direct counts. Uses 1-based cuts, labels 1..n."""
from itertools import permutations, combinations
from collections import Counter
from math import comb, prod

def invsign(p):
    return (-1)**sum(u>v for u,v in combinations(p,2))

def det(A):
    return sum(invsign(p)*prod(A[i][j] for i,j in enumerate(p))
               for p in permutations(range(len(A))))

def cycles(p):
    seen=set()
    lengths=[]
    for i in range(1,len(p)+1):
        if i not in seen:
            k=0
            while i not in seen:
                seen.add(i)
                i=p[i-1]
                k+=1
            lengths.append(k)
    return tuple(sorted(lengths,reverse=True))

for n in range(6,10):
    supp=[(1,2),(2,1)]+[(k,k) for k in range(3,n)]
    A=[[2**sum(k<i and l<j for k,l in supp) for j in range(1,n+1)] for i in range(1,n+1)]
    minors=Counter(A[i][j]*A[k][l]-A[k][j]*A[i][l]
                  for i,k in combinations(range(n),2) for j,l in combinations(range(n),2))
    d=det(A)
    assert min(minors)>=0 and d==-2**sum(range(2,n-1))
    print('n',n,'det',d,'minors (neg,zero,pos)',(0,minors[0],sum(minors.values())-minors[0]),flush=True)
    check=[(k,l) for k in range(1,n) for l in range(1,n) if (k+l)%2==0]
    # Tests the distinct off-diagonal variables and two others, leaving all other q zero.
    four=[(2,3),(3,2),(n-2,n-2),(2,n-2)]
    shapes=[(n-b,b) for b in range(2,(n+1)//2)]
    hist={s:Counter() for s in shapes+[(n,)]}
    for p in permutations(range(1,n+1)):
        c=cycles(p)
        if c not in hist: continue
        def exp(kl):
            k,l=kl
            return sum(x>l for x in p[k:])-max(0,n-k-l)
        hist[c][sum(map(exp,check)),tuple(map(exp,four))]+=1
    for s in shapes:
        a,b=s
        H=Counter()
        T=Counter()
        for c,fac in [(s,a*b),((n,),-n)]:
            for (k,e),v in hist[c].items():
                H[k]+=fac*v
                T[e]+=fac*v
        uni=[sum(v*comb(k,j) for k,v in H.items()) for j in range(max(H)+1)]
        assert min(uni)>=0
        from itertools import product
        multi={u:sum(v*prod(comb(k,j) for k,j in zip(e,u)) for e,v in T.items())
               for u in product(range(3),repeat=4)}
        assert min(multi.values())>=0
        print(s,'checkerboard',sum(uni),'four-variable positive',sum(v>0 for v in multi.values()),
              '/ 81, [1111]',multi[(1,1,1,1)],flush=True)
