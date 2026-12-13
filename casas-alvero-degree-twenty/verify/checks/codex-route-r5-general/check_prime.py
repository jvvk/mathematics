"""Given a prime p, test membership, returning one maximal-multiplicity word.
This utility also works for arbitrary divisors but the theorem assumes primality."""
import sys
from pathlib import Path

def test(p):
    assert p>=2
    rows=[line.split() for line in Path(__file__).with_name("degree8.out").read_text().splitlines()]
    assert len(rows)==876
    hits=[w for n,w,x in rows if int(x,16)%p==0]
    if hits:
        w=min(hits)
        print(p,'bad for 8, example word',w,'maximum multiplicity',2+len(w)-len(w.lstrip('0')))
    else:
        print(p,'good for 8')

if __name__=='__main__':
    for p in sys.argv[1:]: test(int(p))
