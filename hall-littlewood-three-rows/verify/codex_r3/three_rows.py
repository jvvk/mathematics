"""Exact rank-two Kostant telescoping formula for all three-row columns.
Run from workspace: python codex_r3/three_rows.py
"""
from pathlib import Path
import sys as _sys
if _sys.flags.optimize:
    print("REFUSED: run without python -O (checks use assert)"); _sys.exit(2)

from functools import cache
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'compute'))
import hl
T,Q,Z,O=hl.X,hl.X+1,hl.ZERO,hl.ONE
ROOT=Path(__file__).resolve().parents[1]
@cache
def w(a):
    return Z if a<0 else O if a==0 else Q**(a-1)
@cache
def P(a,d):
    if min(a,d)<0:return Z
    return sum((w(a-v)*w(v)*w(d-v) for v in range(min(a,d)+1)),Z)

def odd_transform(seq,A,h):
    """Manifestly positive if seq is coefficientwise nondecreasing, A>=h+1."""
    assert A>=h+1 and h>=0
    return seq(A)-seq(h-1)+sum((T**r*(seq(h+1-r)-seq(h-1-r)) for r in range(1,h+2)),Z)

def even_transform(seq,h):
    assert h>=0
    return sum((T**r*(seq(h-r)-seq(h-r-1)) for r in range(h+1)),Z)

def suffix(a,b,c,j,positive=False):
    if min(a,c)<0 or b<c or c>j:return Z
    h,d=j-b,j-c
    seq=lambda r:P(a,r)
    if h<0:return seq(d)
    if positive:
        return odd_transform(seq,d,h) if b>c else even_transform(seq,h)
    out=seq(d)
    if b>c:
        out+=T*seq(h)
        out+=sum(((T**(l+1)-T**(l-1))*seq(h-l) for l in range(1,h+1)),Z)
    else:
        out+=sum(((T**l-T**(l-1))*seq(h-l) for l in range(1,h+1)),Z)
    return out

def coefficient(mu,lam,positive=False):
    m,k,j=mu;L,B,c=(tuple(lam)+(0,0,0))[:3]
    if len(lam)>3 or L<m or c>j:return Z
    assert sum(mu)==sum(lam) and L>=B>=c>=0
    a,h,d=L-m,B-m,j-c
    direct=suffix(a,B,c,j,positive)
    if h<0:return direct
    seq=lambda r:P(r,d)
    if positive and h>=1:
        assert B>j
        return odd_transform(seq,a,h) if L>B else even_transform(seq,h)
    if L>B:
        direct+=T*seq(h)
        direct+=sum(((T**(l+1)-T**(l-1))*seq(h-l) for l in range(1,h+1)),Z)
    else:
        direct+=sum(((T**l-T**(l-1))*seq(h-l) for l in range(1,h+1)),Z)
    return direct

def positive(p):return all(v>=0 for v in p.coeffs())

def main():
    counts=dict(columns=0,entries=0,nonzero=0,negative=0,mismatches=0,telescoping_mismatches=0)
    by_n=[]
    for n in range(1,16):
        data=json.loads((ROOT/'compute'/'data'/f'n{n:02d}.json').read_text())
        parts=list(map(tuple,data['partitions']));cols=entries=nonzero=0
        for idx,mu in enumerate(parts):
            if len(mu)!=3:continue
            cols+=1
            for row,lam in enumerate(parts):
                got=coefficient(mu,lam);pos=coefficient(mu,lam,True)
                want=hl.flint.fmpz_poly(data['b_t1_t'][row][idx])
                assert got==pos,('telescoping',mu,lam,got,pos)
                assert got==want,('data',mu,lam,got,want)
                assert positive(got),('negative',mu,lam,got)
                entries+=1;nonzero+=bool(got)
        counts['columns']+=cols;counts['entries']+=entries;counts['nonzero']+=nonzero
        by_n.append(dict(n=n,columns=cols,entries=entries,nonzero=nonzero))
        if cols:print(f'n={n}: columns={cols}, entries={entries}, nonzero={nonzero}, mismatches=0',flush=True)
    print('TOTAL',counts,flush=True)
    monotone=0
    for a in range(41):
        for d in range(41):
            assert positive(P(a+1,d)-P(a,d))
            assert positive(P(a,d+1)-P(a,d))
            monotone+=2
    print('Kostant monotonicity differences:',monotone,'negative=0')
    suffix_count=0
    for k in range(1,31):
        for j in range(1,k+1):
            for a in range(k+j+1):
                for c in range((k+j-a)//2+1):
                    b=k+j-a-c
                    s=suffix(a,b,c,j);sp=suffix(a,b,c,j,True)
                    assert s==sp and positive(s),(k,j,a,b,c,s,sp)
                    suffix_count+=1
    print('Suffix groups:',suffix_count,'negative=0, telescoping mismatches=0')
    examples=[]
    for mu,lam in [((2,2,2),(4,2)),((4,3,2),(6,3)),((3,3,3),(3,3,3)),((4,4,4),(6,6)),((6,4,3),(7,4,2)),((3,3,2),(4,4))]:
        out=coefficient(mu,lam)
        print('mu=',mu,'lambda=',lam,'b=',out)
        examples.append(dict(mu=mu,lam=lam,coefficients=list(map(int,out.coeffs()))))
    (ROOT/'codex_r3'/'validation.json').write_text(json.dumps(dict(counts=counts,by_n=by_n,monotonicity_checks=monotone,suffix_groups=suffix_count,examples=examples),indent=2)+'\n')
if __name__=='__main__':
    try:
        main()
    except AssertionError as e:
        print('VALIDATION FAILED:',e); sys.exit(1)
    print('ALL THREE-ROW CHECKS PASS')
