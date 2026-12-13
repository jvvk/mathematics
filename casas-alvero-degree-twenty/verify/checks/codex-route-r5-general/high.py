"""Check the M >= 5 rows alone, including a small trial-division sieve."""
from math import prod
from pathlib import Path
def data():
    rows=[line.split() for line in Path('degree8.out').read_text().splitlines() if line.startswith('8 000')]
    assert len(rows)==14
    for _,w,x in rows:
        n=int(x,16)
        v=n
        factors=[]
        for j in range(2,100001):
            if v==1: break
            while v%j==0:
                factors.append(j)
                v//=j
        assert prod(factors)*v==n
        print(w, factors, 'residual',v)
if __name__=='__main__': data()
