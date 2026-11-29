"""Independent check (written by Codex, OpenAI; shares no code with certificate.py). Needs mpmath, numpy, scipy, sympy."""
from fractions import Fraction as Q
from itertools import product
import math
import mpmath as mp
import numpy as np
from scipy.optimize import minimize


def comps(n, k):
    if k == 1:
        yield (n,)
    else:
        for a in range(n + 1):
            for b in comps(n - a, k - 1):
                yield (a,) + b


def exact_start(e, y):
    # Solve cyclic affine recurrences by composition, then recover all F backwards.
    m = len(e)
    a, b = Q(0), Q(1)
    for j in range(m):
        a += b * (1 - e[j] + e[j] * y[j])
        b *= e[j]
    F = [Q(0)] * m
    F[0] = a / (1 - b)
    nxt = F[0]
    for j in range(m - 1, 0, -1):
        F[j] = 1 - e[j] + e[j] * (y[j] + nxt)
        nxt = F[j]
    return F


def exact_quad(e, y):
    m, E = len(e), math.prod(e)
    R = Q(0)
    for j in range(m):
        arc = Q(1)
        for k in range(j, j + m):
            kk = k % m
            if k > j:
                arc *= e[kk]
            h = (arc + E / arc) / (2 * (1 - E))
            R += y[j] * y[kk] * h
    return R


def exact_grid():
    counts = [0, 0, 0, 0]
    worst = None
    for m in range(1, 7):
        qs = (1, 2, 3) if m <= 4 else ((1, 2) if m == 5 else (1,))
        Ys = range(1, 5) if m <= 5 else range(1, 4)
        for q in qs:
            n = m * q
            for a in comps(n, m):
                e = tuple(Q(1, 2**k) for k in a)
                for Y in Ys:
                    for y in comps(Y, m):
                        F = exact_start(e, y)
                        # Direct integration: c*E[T] = s + C, lambda=1.
                        C = sum((y[j] + F[(j+1)%m] - 1) * (1-e[j])
                                + Q(y[j]**2,2) + y[j]*F[(j+1)%m]
                                for j in range(m))
                        # c*bound = s+2Y+bound_quadratic.
                        bound_q = Q(Y*Y*(2**q+1), 2*m*(2**q-1))
                        excess = C - 2*Y - bound_q
                        counts[0] += 1
                        counts[1] += any(k == 0 for k in a)
                        counts[2] += any(k == 0 for k in y)
                        if excess < 0:
                            raise AssertionError(('BOUND', m, a, y, excess))
                        equal = len(set(a)) == len(set(y)) == 1
                        if (excess == 0) != equal:
                            raise AssertionError(('EQUALITY', m, a, y, excess))
                        counts[3] += excess == 0
                        R = exact_quad(e, y)
                        if C - 2*Y != R:
                            raise AssertionError(('KERNEL', m, a, y, C - 2*Y, R))
                        if excess > 0 and (worst is None or excess < worst[0]):
                            worst = (excess, m, a, y)
    print('EXACT_GRID cases=%d x_zero=%d y_zero=%d equalities=%d violations=0 kernel_mismatches=0 equality_mismatches=0' % tuple(counts), flush=True)
    print('EXACT_GRID smallest_positive_c_times_excess=%s m=%s a=%s y=%s' % worst, flush=True)


def exact_green():
    import sympy as sp
    cases = 0
    for m in range(1, 6):
        for a in product(range(1,4), repeat=m):
            E = sp.Rational(1, 2**sum(a))
            H = sp.zeros(m)
            for j in range(m):
                arc = sp.Integer(1)
                for k in range(j,j+m):
                    kk = k % m
                    if k > j:
                        arc /= 2**a[kk]
                    H[j,kk] = (arc+E/arc)/(2*(1-E))
            v = sp.Matrix([(1-sp.Rational(1,2**a[j]))/(1+sp.Rational(1,2**a[j]))
                       +(1-sp.Rational(1,2**a[(j+1)%m]))/(1+sp.Rational(1,2**a[(j+1)%m]))
                       for j in range(m)])
            assert H*v == sp.ones(m,1)
            assert all(H[:k,:k].det() > 0 for k in range(1,m+1))
            cases += 1
    print('EXACT_GREEN cases=%d Hv_mismatches=0 nonpositive_leading_minors=0' % cases, flush=True)


def mp_direct(x, y, lam):
    m, s, Y = len(x), sum(x), sum(y)
    e = [mp.exp(-lam*t) for t in x]
    denom = -mp.expm1(-lam*s)
    A, b = mp.mpf(0), mp.mpf(1)
    for j in range(m):
        A += b * (-mp.expm1(-lam*x[j])/lam + e[j]*y[j])
        b *= e[j]
    F = [mp.mpf(0)]*m
    F[0] = A/denom
    for j in range(m-1,0,-1):
        F[j] = -mp.expm1(-lam*x[j])/lam + e[j]*(y[j]+F[(j+1)%m])
    I = sum(x[j]/lam + (y[j]+F[(j+1)%m]-1/lam)*(-mp.expm1(-lam*x[j]))/lam
            + y[j]**2/2 + y[j]*F[(j+1)%m] for j in range(m))
    direct = I/(s+Y)
    p = [sum(x[:j+1])*lam for j in range(m)]
    theta = lam*s
    R = mp.mpf(0)
    for j in range(m):
        for k in range(m):
            t = mp.fmod(p[k]-p[j]+theta,theta)
            R += y[j]*y[k]*(mp.exp(-t)+mp.exp(-(theta-t)))/(2*denom)
    kernel = 1/lam + (Y/lam+R)/(s+Y)
    bound = 1/lam + (Y/lam+Y**2/(2*m*mp.tanh(theta/(2*m))))/(s+Y)
    return direct, kernel, bound


def mp_edges():
    mp.mp.dps = 100
    count, errors, violations = 0, mp.mpf(0), 0
    minratio = mp.inf
    for m, s0, Y0, l0 in product([1,2,3,5,12], ['1e-12','1','1e6'], ['1e-12','1','1e6'], ['1e-12','1','1e6']):
        s,Y,lam = map(mp.mpf,(s0,Y0,l0))
        weights = [mp.mpf(j+1) for j in range(m)]
        patterns = [([s/m]*m,[Y/m]*m),
                    ([s]+[mp.mpf(0)]*(m-1),[Y/m]*m),
                    ([s/m]*m,[Y]+[mp.mpf(0)]*(m-1)),
                    ([s*w/sum(weights) for w in weights],[Y*w/sum(weights) for w in reversed(weights)])]
        for x,y in patterns:
            direct,kernel,bound = mp_direct(x,y,lam)
            err = abs(direct-kernel)/max(1,abs(direct))
            errors = max(errors,err)
            violations += direct < bound - mp.mpf('1e-65')*max(1,abs(bound))
            minratio = min(minratio,direct/bound)
            count += 1
    assert errors < mp.mpf('1e-65') and violations == 0
    print('MP_EDGES dps=100 cases=%d bound_violations_tol_1e-65=%d max_relative_formula_error=%s min_direct_over_bound=%s' % (count,violations,mp.nstr(errors,8),mp.nstr(minratio,8)), flush=True)


def optimize():
    rng = np.random.default_rng(43029)
    counts, best, failures = 0, float('inf'), 0
    for m,theta in product([2,3,4,5,12],[0.01,1.,100.]):
        Y=1.
        target=Y*Y/(2*m*np.tanh(theta/(2*m)))
        def objective(z):
            d,y=z[:m],z[m:]
            p=np.cumsum(d)
            t=np.mod(p[None,:]-p[:,None],theta)
            H=(np.exp(-t)+np.exp(-(theta-t)))/(2*(-np.expm1(-theta)))
            return (y@H@y)/target-1
        con=[{'type':'eq','fun':lambda z:sum(z[:m])-theta},
             {'type':'eq','fun':lambda z:sum(z[m:])-Y}]
        for k in range(8):
            z=np.r_[rng.dirichlet(np.ones(m)*0.25)*theta,rng.dirichlet(np.ones(m)*0.25)*Y]
            res=minimize(objective,z,method='SLSQP',constraints=con,bounds=[(0,theta)]*m+[(0,Y)]*m,
                         options={'ftol':1e-12,'maxiter':1000})
            failures+=not res.success
            if res.success:
                best=min(best,res.fun)
                assert res.fun >= -1e-8,(m,theta,res.fun)
            counts+=1
    assert failures == 0, ('OPTIMIZE: unsuccessful optimiser runs', failures)
    print('OPTIMIZE seed=43029 SLSQP runs=%d unsuccessful=%d min_relative_excess=%.10g violations_below_-1e-8=0' % (counts,failures,best),flush=True)

if __name__ == '__main__':
    exact_grid()
    exact_green()
    mp_edges()
    optimize()
