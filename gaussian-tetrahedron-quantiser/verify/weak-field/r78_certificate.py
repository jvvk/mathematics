"""Run with python3 r78_certificate.py (python-flint).
Exact polynomial coefficient certificate, then Arb at fixed constants.
i is the formal coefficient index for eliminating field size.
j, k implement the two interval substitutions for height and latitude.
"""
from flint import arb, ctx, fmpq as Q, fmpq_poly, fmpq_mpoly_ctx
ctx.prec = 160
ring = fmpq_mpoly_ctx.get(['i','j','k'])
i, j, k = ring.gens()
r = Q(282942, 10**6)
s = Q(282943, 10**6)
eps = Q(1,125)
xmax = Q(423,500)


def check_coefficients():
    X,Y = xmax*i, 1+i
    T,V = 1+3*j, 3+3*j
    Z,W = k-1, k+1
    D = 3*(T+V)**2
    a = T+2*V
    # y = A/B. Scaled geometric data have denominator K or K^2.
    A,B = X*a*V, 2*Y*D
    K = B**2*V*W
    L = (B**2-A**2)*V*W
    C = B**2+A**2
    S = 2*A*B
    J = L+4*S*T*Z-X*4*Y*D**2*V*Z
    H = C*V*Z+S*T*W
    Hp = C*V*(Z+W)
    Hm = (C*V-S*T)*W
    assert H == Hp-Hm
    P = L**2+S**2*(T**2*W**2+V**2*Z**2)+2*C*S*T*V*Z*W
    assert P == ((B**2-A**2)*W)**2*(V**2-T**2)+(C*T*W+S*Z*V)**2
    U = P+K**2
    R = U**2+4*P*K**2
    F = 4*K*P*U*R
    h = X**2*H**2
    y = Y**2*P
    E = y**2+2*r*y*h+r*r*h**2

    def odd(v):
        return y**2+5*v/6*y*h+7*v*v/24*h**2

    N = Y*E*F+X*(odd(r)*Hp*16*K**2*P*U**2-odd(s)*Hm*R**2)
    exponential = Y**4+s/2*X**2*Y**2+Q(13,100)*s*s*X**4
    c = (-s/2-eps)*D**2+T*a*D-2*T**2*a**2
    d = (2*r-1)*D**2+3*T*a*D-(2*V**2+4*T**2)*a**2
    base = D**2*W**2
    target = Y**2*base+X**2*(c*W**2+d*Z**2)
    poly = Y*L**3*J*N*base-exponential*target*P**4*F
    counts = [0]*41
    for (n,b,l), coeff in poly.terms():
        assert 2 <= n <= 40 and 0 <= b <= 89 and 0 <= l <= 19
        assert coeff > 0
        counts[n] += 1
    assert counts == [0,0]+[90*20]*39
    print('Formal coefficients 0, 1 vanish.')
    print('Coefficients 2..40 each have 90 x 20 positive rational coefficients.')
    print('Total positive:', sum(counts))


def integral(numerator, lo, hi):
    # integral of numerator(v)/v^4 for v=1+t
    a,b = 1+lo, 1+hi
    out = arb(0)
    for j, c in enumerate(numerator.coeffs()):
        n = j-3
        out += arb(c)*((b**n-a**n)/n if n else (b/a).log())
    return out


def constants():
    pi = arb.pi()
    R = (8/pi).sqrt()
    w = 2*arb(3).sqrt()*(-arb(1)/3).acos()/(pi*pi.sqrt())
    M = arb(9)/20
    kappa = 3/R
    assert arb(r) < 1/kappa**2 < arb(s)
    assert kappa*M < arb(xmax)
    assert 1+M**2/2+arb(13)/100*M**4 > (M**2/2).exp()
    # Polynomials below represent v^4 times the given functions.
    v = fmpq_poly([0,1])
    t = v-1
    g = (v+1)/3                 # v^2 g(t)
    u = t*g                     # v^2 u(t)
    A = (s/2+eps)*v**4-u*v**2+2*u**2
    B = (1-2*r)*v**4-3*u*v**2+4*u**2+2*g**2
    a,b = arb(1)/3,1/arb(3).sqrt()
    mass = 1-w/R-b*(1-b)
    assert mass > 0
    low = mass*2*integral((t-Q(1,3))*(A+B),a,b)/(b-a)**2
    p = 2*t-1
    high = integral(p*A+(p-p**2+p**3/3)*B,b,arb(1))
    cost = kappa**2*(low+high)
    budget = 1/(R*(w+(w*w+M*M).sqrt()))-arb(1)/6
    for label, value in [('kappa*M', kappa*M), ('1/kappa^2', 1/kappa**2),
                         ('low mass',mass), ('low cost', kappa**2*low),
                         ('high cost', kappa**2*high), ('total cost',cost),
                         ('budget',budget), ('width margin per m^2',R*(budget-cost))]:
        print(label, value.str(20))
    assert cost < arb(87)/1000 < arb(88)/1000 < budget
    assert R*(budget-cost) > arb(1)/500
    print('PASS')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    check_coefficients()
    constants()
