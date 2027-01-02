if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
"""Structural verification of the integer records and reported witnesses."""
from math import isqrt
from pathlib import Path
def factors(n):
    a=[]
    p=2
    while p*p<=n:
        while n%p==0:
            a.append(p);n//=p
        p=3 if p==2 else p+2
    if n>1:a.append(n)
    return a
primes = [p for p in range(3,16001,2) if factors(p)==[p]]
def analyze(filename,full):
    lo=4000000000003 if filename=='continuation.out' else 200001
    top=0
    rows=Path(filename).read_text().splitlines()
    for j,line in enumerate(rows):
        fields=line.split()
        u,v=map(int,fields[0].split('..'))
        assert u==lo and v>=u and v%2
        lo=v+2
        prime,n=[int(t.split('=')[1]) for t in fields[-2:]]
        assert u<=n<=v and n%2==1 and factors(prime)==[prime]
        if full:
            assert int(fields[1].split('=')[1])==(v-u)//2+1
            # Check that all earlier candidates fail for this witness
            for p in primes:
                if p>=prime:break
                k=(n-p)//2
                assert k%2==0 or isqrt(k)**2==k or any(k%r==0 for r in primes)
            m=(n-prime)//2
            assert m%2 and m>1 and n%prime
            f=factors(m)
            assert len(f)<=2 and len(f)==len(set(f)) and min(f)>16000
        else:
            m=n-2*prime
            f=factors(m)
            assert m>0 and len(f)<=2
        if prime>top:top,record,decomp=prime,n,f
    last={'uniform.out':8000000000003,'finite8.out':8000000000003,'continuation.out':23000000000003}
    assert lo==last[filename]
    print(filename,'rows',len(rows),'end',lo-2,'peak',top,'at',record,'remaining primes',decomp)
analyze('finite8.out',False)
analyze('continuation.out',False)
analyze('uniform.out',True)
