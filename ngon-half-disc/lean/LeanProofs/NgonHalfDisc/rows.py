"""Generate strict rational endpoints. Only Table.lean is used in the proof."""
from fractions import Fraction as Q
from math import comb, factorial, prod, ceil, floor
from pathlib import Path


def limits(m, z):
    k = m - 1
    def den(d):
        return prod(range(m+1, m+1+d))
    ex = Q(6, den(2))
    sq = Q(36*(m+19), den(5))
    cu = Q(362880+12960*k+216*k*(k-1), den(8))
    a = Q('0.823')*m
    b = m*Q('1.8929')+comb(m,2)*Q('0.823')**2
    g = Q('0.38')/Q('2.15908')
    c = (Q('1.38')**m-1-a*g-b*g*g)/g**3

    def tilted(d, r=k):
        return sum(comb(d,i)*z**(d-i)*(1-z)**i*factorial(i)/prod(range(r+1,r+1+i))
                   for i in range(d+1))

    def weighted(d):
        return (1-z)**3*ex*k/m*tilted(d,k+3)

    gain = (1+a*(tilted(3)+weighted(0))+b*(tilted(6)+2*weighted(3))
            +c*(tilted(9)+3*weighted(6))-(2/(1+z))**k)
    upper = 1+a*ex+b*sq+c*cu-m*(1-z)**k*gain
    rates = map(Q, ('1.196','3.726','1.554','9.103'))
    cost = m*sum(a*Q('0.43')**(k+d)*factorial(d)/prod(range(m,m+d))
                 for d,a in enumerate(rates,1))
    lower = (1+Q('0.822')*ex-Q('0.406')*120/den(4)+Q('1.14')*sq-cost)**m
    return 1-upper*(m+1)/2**m, 1-lower*(m+1)/2**m


src = (Path(__file__).resolve().parents[3] / "verify" / "certificates" / "table.txt").read_text().splitlines()
out = ['import LeanProofs.NgonHalfDisc.Tangent','noncomputable section','namespace Ngon',
       'set_option maxHeartbeats 1000000']
print(" n 100z Lean lower   Lean upper   source lower   source upper   shared digits")
for n in range(5,26):
    l,u,z = max((*limits(n-1,Q(i,100)),i) for i in range(50,61))
    L = f'0.{ceil(l*10**10)-1:010d}'
    U = f'0.{floor(u*10**10)+1:010d}'
    a,b = src[n-5].split()[2:4]
    assert Q(L)<Q(b) and Q(a)<Q(U)
    prefix = next(i for i in range(10) if L[i+2]!=U[i+2])
    print(f"{n:2d} {z:4d} {L} {U} {a} {b} {prefix}")
    out.append(f'''
theorem p{n}_interval : {L} < p {n} ∧ p {n} < {U} := by
  apply interval_rule {n-2} (z := 0.{z}) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]''')
(Path(__file__).resolve().parent / 'Table.lean').write_text('\n'.join(out)+'\nend Ngon\n')
