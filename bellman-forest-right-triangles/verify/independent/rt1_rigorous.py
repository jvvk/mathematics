"""Claude's rigorous recheck of the RT1 circular-regime lower bound on [0.70, k*] (independent of Codex verify.py).
Interval arithmetic (mpmath.iv) over k-boxes. For each box: bracket the root h of (1), enclose a, b, L,
then verify Case A inequalities (7), Case B and Case C interval-sum bounds |S|^2 L^2 < W^2 for every
permitted interval (vector arrays derived by Claude from the rotation formulas). Only the weight tables
(p,q,w,T at knots, units 1e-5) and Case C linear weights are taken from Codex's report, as data.
Progress is written to rt1_rigorous.json after each block; rerun resumes."""
from boxes import ball
import json, os, sys, math
from mpmath import mp, mpf
mp.dps = 30
from flint import arb, ctx
ctx.prec = 160
class _IV:
    atan = staticmethod(lambda x: x.atan()); sqrt = staticmethod(lambda x: x.sqrt())
    sin = staticmethod(lambda x: x.sin()); cos = staticmethod(lambda x: x.cos())
    @staticmethod
    def mpf(x):
        if isinstance(x, list): return ball(mpf(x[0]), mpf(x[1]))
        return arb(str(x))
iv = _IV()
ROWS1 = [(55478,20738,15018,74903),(56321,18867,16193,73282),(57234,16338,17904,71242),(58084,13880,19559,69306)]
ROWS2 = [(57434,18263,16449,72987),(57792,19036,15440,73191),(58141,19757,14491,73309),(58929,18072,15493,72126),
         (59421,17135,15985,71115),(59479,17690,15392,70569),(59546,18249,14792,70041)]
KSTAR_HI = mpf('0.78497785870')
def F_of(k, h):
    """returns F = z(cot a + r) - 1 + 2y and the enclosures a, b, z, X, y (interval inputs)."""
    r = 1/k; R = r + k
    a = 2*iv.atan(h); sa = 2*h/(1+h*h); ca = (1-h*h)/(1+h*h)
    sb = (r*ca - sa)/2; cb = iv.sqrt(1 - sb*sb); b = iv.atan(sb/cb)
    z = (1 + (k*sb - 1)/cb)/R; X = 1 - r*z; y = (k - h)/R
    return z*(ca/sa + r) - 1 + 2*y, dict(a=a, b=b, sa=sa, ca=ca, sb=sb, cb=cb, z=z, X=X, y=y, r=r, R=R)
def hroot_float(k):
    lo, hi = 1e-6, 0.25
    for _ in range(200):
        m = (lo+hi)/2
        # float evaluation
        kk = float(k); r = 1/kk; R = r+kk; a = 2*math.atan(m); sb = (r*math.cos(a)-math.sin(a))/2; cb = math.sqrt(1-sb*sb)
        z = (1+(kk*sb-1)/cb)/R; X = 1-r*z; y = (kk-m)/R; f = z*(1/math.tan(a)+r)-1+2*y
        if f > 0: lo = m
        else: hi = m
    return (lo+hi)/2
def interp(rows, k0, step, k):
    # linear interpolation in k (interval); rows at k0 + i*step
    i = int(math.floor((float(k.mid()) - float(k0))/float(step))); i = max(0, min(i, len(rows)-2))
    ki = arb(k0) + i*arb(step); lam = (k - ki)/arb(step)
    return [(arb(rows[i][j]) + (arb(rows[i+1][j]) - arb(rows[i][j]))*lam)*arb('1e-5') for j in range(4)], i
def lt(x, y):  # certified x < y for balls
    return bool((y - x) > 0)
def norm2(v): return v[0]**2 + v[1]**2
def check_box(k0, k1):
    k = iv.mpf([k0, k1])
    hm0, hm1 = hroot_float(k0), hroot_float(k1)
    for pad in ('1e-9', '1e-8', '1e-7', '1e-6', '1e-5', '1e-4'):
        h_lo, h_hi = mpf(min(hm0, hm1)) - mpf(pad), mpf(max(hm0, hm1)) + mpf(pad)
        f_lo, _ = F_of(k, iv.mpf(h_lo)); f_hi, _ = F_of(k, iv.mpf(h_hi))
        if f_lo > 0 and f_hi < 0: break
    else:
        return 'bracket-fail'
    h = iv.mpf([h_lo, h_hi]); _, P = F_of(k, h)
    a, b, sa, ca, sb, cb, r, R = (P[n] for n in 'a b sa ca sb cb r R'.split())
    t = iv.atan(k); s = k/iv.sqrt(1+k*k); c = 1/iv.sqrt(1+k*k)
    L = cb - (2*(sb - sa) + (k - r)*(ca - cb))/R + 2*(b - a)/R
    out = []
    if not (lt(iv.mpf(0), a) and not bool(b - a < 0) and lt(b, t) and lt(L, iv.mpf(1))): return 'domain-fail'
    # ---- Case A, inequalities (7)
    q = 2*sa/R; p = L - 2*(b - a)/R - q; g = (b - a)/R; D0 = R*(p - q)
    A = [lt(q, p), lt(iv.mpf(0), q), lt((p+g)/s + g/c, 1), lt((q+g)/c + R*g, 1), lt(g/s, sa),
         lt((p+g)/c + R*g, 1), lt(D0 + g/s, 2*sa), lt((q + g + g/c)**2 + (r*q + g/s + D0)**2, 1)]
    if not all(A): return 'caseA-fail %s' % A
    # ---- Case B
    if float(k1) <= 0.73 + 1e-15:
        (pB, qB, wB, TB), _ = interp(ROWS1, '0.70', '0.01', k); d0 = mpf('0.07')
    else:
        (pB, qB, wB, TB), _ = interp(ROWS2, '0.73', '0.01', k); d0 = mpf('0.12')
    dl = iv.atan(arb(str(d0))); u = t - dl
    if not (lt(iv.mpf(0), dl) and lt(dl, t - b) and lt(iv.mpf(0), pB) and lt(iv.mpf(0), qB) and lt(iv.mpf(0), wB)):
        return 'caseB-domain-fail'
    sd, cd = iv.sin(dl), iv.cos(dl)
    left = [(wB*sd/s, wB*cd/s), (pB, r*pB), (qB, -k*qB), (R*wB*iv.sin(u), -R*wB*iv.cos(u)), (iv.mpf(0), -TB)]
    right = [(pB, k*pB), (wB*cd/c, wB*sd/c), (qB, -r*qB), (iv.mpf(0), TB - R*pB)]
    W = pB + qB + wB
    def sums(arr, allowed):
        res = []
        for i in range(len(arr)):
            for j in range(i+1, len(arr)+1):
                if allowed(i, j, len(arr)):
                    res.append((sum((v[0] for v in arr[i:j]), iv.mpf(0)), sum((v[1] for v in arr[i:j]), iv.mpf(0))))
        return res
    # left: without down (j < n): may not contain index 0 (delta, not early); with down (j == n): must contain index 1 (t)
    allowB = lambda i, j, n: (i >= 1) if j < n else (i <= 1)
    allS = sums(left, allowB) + sums(right, lambda i, j, n: True)
    if not all(lt(norm2(S)*L*L, W*W) for S in allS): return 'caseB-fail'
    # ---- Case C
    dk = k - arb('0.7')
    pC = arb('0.80260') - arb('0.614')*dk; qC = arb('0.11500') + arb('0.82')*dk; TC = arb('0.91300') - arb('0.89')*dk
    leftC = [(pC, r*pC), (qC, -k*qC), (iv.mpf(0), -TC)]
    rightC = [(pC, k*pC), (qC, -r*qC), (iv.mpf(0), TC - R*pC)]
    WC = pC + qC
    allowC = lambda i, j, n: (i >= 1) if j < n else True   # t (index 0) only with down
    allC = sums(leftC, allowC) + sums(rightC, lambda i, j, n: True)
    if not all(lt(norm2(S)*L*L, WC*WC) for S in allC): return 'caseC-fail'
    return 'ok'
def check_split(k0, k1, depth=0):
    res = check_box(k0, k1)
    if res == 'ok' or depth >= 14: return res if res == 'ok' else res + ' @[%s,%s]' % (k0, k1)
    m = (k0 + k1)/2
    a = check_split(k0, m, depth+1)
    return a if a != 'ok' else check_split(m, k1, depth+1)
if __name__ == '__main__':
    width = mpf(sys.argv[1]) if len(sys.argv) > 1 else mpf('0.0001')
    prog = 'rt1_rigorous.json'
    st = json.load(open(prog)) if os.path.exists(prog) else {'done': {}, 'width': str(width)}
    k = mpf('0.70'); idx = 0; boxes = []
    while k < KSTAR_HI:
        k1 = min(k + width, KSTAR_HI); boxes.append((k, k1)); k = k1
    for idx, (k0, k1) in enumerate(boxes):
        key = str(idx)
        if key in st['done']: continue
        st['done'][key] = [str(k0), str(k1), check_split(k0, k1)]
        if idx % 50 == 0 or idx == len(boxes)-1:
            json.dump(st, open(prog, 'w'))
            bad = [v for v in st['done'].values() if v[2] != 'ok']
            print(f"{len(st['done'])}/{len(boxes)} boxes, failures {len(bad)}", flush=True)
    json.dump(st, open(prog, 'w'))
    bad = [v for v in st['done'].values() if v[2] != 'ok']
    print('TOTAL', len(st['done']), 'boxes; failures', len(bad), bad[:10])
