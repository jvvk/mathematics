"""Random scan of the order of the two reproduction numbers and of their monotonicity, and of the growth rate in p.
The survival curves S(a) are not compared. NaN or a failed Euler-Lotka identity (alpha >= 0) aborts the run."""
import sys, numpy as np
from multiprocessing import Pool
from explore import growth, R_corr, R_closed
def one(seed):
    rng = np.random.default_rng(seed)
    be, ga, de = 10**rng.uniform(-1, 1.3), 10**rng.uniform(-2, .5), 10**rng.uniform(-2, .7)
    P = np.linspace(.05, .95, 7); F = [1, 1.2, 1.5, 2, 3, 5]
    rp = [growth(be, ga, de, p) for p in P]; q = rng.uniform(.05, .95); rd = [growth(be, ga, de*f, q) for f in F]
    for al, R, ck in rp+rd:
        if not (np.isfinite([al, R, ck]).all() and (al < 0 or abs(ck-1) < 1e-5)): raise ArithmeticError((be, ga, de, al, R, ck))
    bad = []
    for name, seq in (('p', rp), ('delta', rd)):
        for x, y in zip(seq, seq[1:]):
            if not y[1] < x[1]-1e-9: bad.append((name, 'alpha>=0' if y[0] >= 0 else 'alpha<0', be, ga, de, x, y))
    for x, y in zip(rp, rp[1:]):
        if x[0] >= 0 and not y[0] < x[0]: bad.append(('growth rate', be, ga, de, x, y))
    for p, (al, R, _) in zip(P, rp):
        Ri = R_closed(be, ga, de, p)
        if not (np.isfinite(Ri) and Ri > 0): raise ArithmeticError((be, ga, de, p, Ri))
        if abs(al) > 1e-4 and not (R-Ri)*al > 0: bad.append(('order', al, R, Ri))
    for name, seq in (('R_ind p', [R_closed(be, ga, de, p) for p in P]), ('R_ind delta', [R_closed(be, ga, de*f, q) for f in F])):
        if not (np.isfinite(seq).all() and (np.diff(seq) < 0).all()): bad.append((name, be, ga, de, seq))
    return sum(x[0] >= 0 for x in rp), sum(x[0] >= 0 for x in rd), bad
if __name__ == '__main__':
    with Pool(6) as P: r = P.map(one, range(300))
    print('sets', len(r), 'growing points p/delta', sum(x[0] for x in r), sum(x[1] for x in r),
          'sets with two or more growing points p/delta', sum(x[0] > 1 for x in r), sum(x[1] > 1 for x in r)); B = sum((x[2] for x in r), [])
    print('failures', len(B)); [print(b) for b in B[:8]]
    sys.exit(1 if B else 0)
