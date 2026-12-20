"""Standalone exact proof for every law supported on the 51 original histories."""
from functools import cache
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import csv

if not __debug__:
    raise SystemExit("Run without -O.")
HERE = Path(__file__).resolve().parent
P = [p for p in permutations(range(4)) if p[0] != 0]
MASK = {(a,b): sum(1 << i for i,p in enumerate(P) if p[b]==a)
        for a,b in product(range(4),repeat=2)}
ALL = (1 << len(P))-1


@cache
def free(s):
    if s==0:
        return 0
    return s.bit_count()+min(free(s & ~m) for m in MASK.values() if s & m)


@cache
def fixed(s,suffix):
    if s==0:
        return 0
    if not suffix:
        return free(s)
    return s.bit_count()+min(fixed(s & ~MASK[a,suffix[0]],suffix[1:]) for a in range(4))


def cost(u,v):
    """Twice the sum over all 18 permutations. Denominator for the mean is 36."""
    if len(u)>len(v):
        u,v = v,u
    s,elapsed = ALL,0
    for a,b in zip(u,v):
        elapsed += s.bit_count()
        s &= ~MASK[a,b]
    if u==v:
        return 2*elapsed+5*s.bit_count()
    return 2*(elapsed+fixed(s,v[len(u):]))


def check_marginals():
    # Check the eigenvalue claim by testing a full basis of integer vectors.
    for k in (1,2,3,4):
        prior = [p for p in P if all(p[j]!=j for j in range(k))]
        m = [[sum(p[b]==a for p in prior) for b in range(4)] for a in range(4)]
        assert all(sum(row)==len(prior) for row in m)
        # Orthogonal contrasts within visited and unvisited sets, and between them.
        vectors = []
        for lo,hi in [(0,k),(k,4)]:
            for j in range(lo+1,hi):
                vectors.append([int(lo<=i<j)-(j-lo)*int(i==j) for i in range(4)])
        if k<4:
            vectors.append([4-k]*k+[-k]*(4-k))
        assert len(vectors)==3
        for i,w in enumerate(vectors):
            assert sum(w)==0 and any(w)
            assert all(sum(a*b for a,b in zip(w,v))==0 for v in vectors[:i])
            y = [sum(a*b for a,b in zip(row,w)) for row in m]
            j = next(j for j in range(4) if w[j])
            assert y[j]*w[j]<=0 and all(a*w[j]==b*y[j] for a,b in zip(y,w))


def main():
    check_marginals()
    with (HERE.parent/"lower"/"obstruction.csv").open() as f:
        words = [tuple(map(int,row[0])) for row in csv.reader(f)]
    assert len(set(words))==len(words)==51
    assert all(u[:len(v)]!=v for u in words for v in words if u!=v)
    expanded = [u+w for u in words for w in product(range(4),repeat=2)]
    with (HERE/"support.csv").open() as f:
        z = [list(map(int,row)) for row in csv.reader(f)]
    assert len(z)==len(expanded) and all(len(r)==100 for r in z)
    minimum = None
    for i,u in enumerate(expanded):
        for j in range(i+1):
            c = cost(words[i//16],words[i//16]) if i//16==j//16 else cost(u,expanded[j])
            dot = sum(a*b for a,b in zip(z[i],z[j]))
            value = c*10**12 - 36*dot
            if minimum is None or value<minimum:
                minimum = value
    r = Fraction(minimum,36*10**12)
    assert r>Fraction("3.4199")
    print("All 51-history mixtures, conditional lower bound",r,float(r))
    print("In days",1+3*r/4,float(1+3*r/4))


if __name__=="__main__":
    main()
