"""Rigorous p4 via an exact power series and Arb ball arithmetic."""
from flint import arb, fmpq, fmpq_poly, ctx
from math import factorial
ctx.prec = 300
N = 160
pi = arb.pi()
L = (4/pi).log()
assert 0 < L < arb(1)/4
# h = ((exp(2t)-1)/(2t))^(-1/2), solve 2 g h' + g' h = 0
g = [fmpq(2**j, factorial(j+1)) for j in range(N+1)]
h = [fmpq(1)]
for j in range(1,N+1):
    h.append(-sum((2*j-i)*g[i]*h[j-i] for i in range(1,j+1))/(2*j))
assert (fmpq_poly(h)**2*fmpq_poly(g))%(fmpq_poly([0,1])**(N+1)) == 1
# Dirichlet factors Gamma(j+1/2)/Gamma(1/2)
P = fmpq_poly([c*fmpq(factorial(2*j),4**j*factorial(j)) for j,c in enumerate(h)])
# Integral of product, normalized by integral of product of 1/sqrt(2t_i)
weight=arb(1)
total=arb(0)
for j,c in enumerate((P**3).coeffs()):
    total+=weight*c
    weight*=2*L/(2*j+5)
# Cauchy: |h_j| <= 2*2^j (h analytic, |h| <= 2 on |t| <= 1/2), so the tail on [0,L] is sum_{j>N} 2(2L)^j
err=2*(2*L)**(N+1)/(1-2*L)
assert err < arb('6e-51')
bound=(1+err)**3-1
base=24/pi**3*(4*pi/3)*(L/2)**arb('1.5')
p=base*(total+arb(0,bound))
print('p4 =',p)
assert p.rad() < arb('1e-46')
assert arb('0.1264937239601') < p < arb('0.1264937239603')
# the printed 48-place value is correctly rounded: every point of the ball is within half a unit
assert abs(p-arb('0.126493723960229563174324314039927184784534718569')) < arb('2.5e-49')
print('rad =', p.rad().str(3), '; 48-place rounding certified')
