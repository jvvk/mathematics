"""Claude: RT2 with reflections, SLOPING construction on [.46822, k_s] (both.md extension), own code with engine2.
Certifies per k-box: root of (1) bracketed, all domain inequalities, the late-both lower bound (all non-tight
permitted intervals strictly inside the unit disc; tight families by the hand argument, its inequalities certified),
and both early auxiliary cases (capweights.json used as DATA only). Checkpoints per thousandth."""
from boxes import ball
import json, math, os, sys
from flint import arb, ctx
from mpmath import mpf
import mpmath as mp
import engine2 as E
from rt2b_cons import solve
import rt2b_slope as KR
ctx.prec = 160
CW = json.load(open('../certificates/RT2/capweights.json'))
PROG = 'rt2b_lower_slope.json'
SIGN_D = True   # require d > 0 (False on the straddle box around k_s, where d' < 0 is used instead)

def Q(k, h):
    """arb quantities of the construction; k, h arb (balls allowed)."""
    t = k.atan(); s, c = t.sin(), t.cos(); r = 1/k; R = r + k
    x = (1 - R*h)/2; w = c - 1 + k*h; D = 2*x + w; m2 = (1-r*h)**2 + (s-h)**2 - s**2
    if not (m2 > 0): return None
    m = m2.sqrt(); n = c - R*h
    a = arb.atan2(1 - r*h, s - h) + (m/s).atan()
    b = arb.atan2(D + k*h, s - 2*h) - (n/s).atan()
    p = arb(1)/2 - a.cos(); A = b.cos() - k*(b.sin() - a.sin())
    F = R*p + r*A + k*(a.cos() - b.cos()) - b.sin()
    return dict(t=t, s=s, c=c, r=r, R=R, h=h, x=x, w=w, D=D, m=m, n=n, a=a, b=b, p=p, A=A, F=F,
                L=2*(x + m + s*(b - a) + n), W=2*(p + c*A + s*(b - a)))

def bracket(k0, k1):
    kb = ball(k0, k1)
    h0, h1 = float(solve(mpf(k0))), float(solve(mpf(k1)))
    for pad in (1e-12, 1e-10, 1e-8, 1e-7, 1e-6, 1e-5):
        hl, hh = min(h0, h1) - pad, max(h0, h1) + pad
        ql, qh = Q(kb, arb(repr(hl))), Q(kb, arb(repr(hh)))
        if ql is None or qh is None: continue
        if ql['F'] > 0 and qh['F'] < 0:
            hb = arb(repr((hl+hh)/2), repr((hh-hl)/2*1.0000001))
            q = Q(kb, hb)
            if q is not None: return kb, q
    return kb, None

def domain(q):
    """the strict inequalities of both.md for the main formula, plus those the lower bound uses."""
    a, b, s, c, k, t = q['a'], q['b'], q['s'], q['c'], q['s']/q['c'], q['t']
    d1 = a.cos() - b.cos(); d2 = b.sin() - a.sin(); X = d1 + k*d2; Y = k*d1 - d2
    tests = {
        'h>0': q['h'] > 0, 'x>0': q['x'] > 0, 'w>0': q['w'] > 0, 'H>0': q['H'] > 0, 'm>0': q['m'] > 0, 'n>0': q['n'] > 0,
        'p>0': q['p'] > 0, 'A>0': q['A'] > 0, 'pi/2-t<a': a > E.PI/2 - t, 'a<b': a < b, 'b<pi/2': b < E.PI/2,
        '2a+t>pi': 2*a + t > E.PI, 'c+(b-a)/2<1': c + (b - a)/2 < 1,
        'row3 full': (a.cos() + X)**2 + (-a.sin() + Y)**2 < 1,
        'A<2cos b': q['A'] < 2*b.cos(), 'Rp+rA<1': q['R']*q['p'] + q['r']*q['A'] < 1,
        # p + A = 2 s^2 is equation 4 of the system itself: exact for the enclosed root, no test needed
    }
    if SIGN_D: tests['d>0'] = q['d'] > 0
    return [n for n, v in tests.items() if not v]

FIXED = {0: ('0.291', '0.163', '0.291', '0.163', '0.745'), 1: ('0.314', '0', '0.292', '0.269', '0.720')}
def cw(kb, row):
    return tuple(arb(v) for v in FIXED[row])

def lower_box(k0, k1):
    kb, K = KR.krawczyk(k0, k1)
    if K is None: return 'krawczyk'
    qb = KR.derived(kb, K)
    if not qb['acute']: return 'acute'
    bad = domain(qb)
    if bad: return 'domain ' + ','.join(bad)
    kmf = (mpf(k0) + mpf(k1))/2; km = arb(str(kmf))
    qm = KR.derived(km, [arb(mp.nstr(v, 45)) for v in KR.point(kmf)])
    pick = lambda k, name: qm[name] if k is km else qb[name]
    tm, tb = qm['t'], qb['t']
    thr = {'L': [(tm, tb)], 'R': [(tm, tb)]}
    # ---- t late on both sides: masses p at 0, cA at pi+t, density s on t+[a,b], direct and mirrored
    atoms, bands = [], []
    # mirror image of a test at rotation u is the mirrored system at rotation -u
    for mir, sg in ((False, 1), (True, -1)):
        atoms.append((lambda k: arb(0), lambda k: pick(k, 'p'), 'p0', (), mir))
        atoms.append((lambda k, sg=sg: sg*(E.PI + pick(k, 't')), lambda k: pick(k, 'c')*pick(k, 'A'), 'cA', (), mir))
        if sg == 1:
            bands.append((lambda k: pick(k, 't') + pick(k, 'a'), lambda k: pick(k, 't') + pick(k, 'b'), lambda k: pick(k, 's'), 'b', mir))
        else:
            bands.append((lambda k: -pick(k, 't') - pick(k, 'b'), lambda k: -pick(k, 't') - pick(k, 'a'), lambda k: pick(k, 's'), 'b', mir))
    # down total, split equally
    L0, R0, W = E.build(km, kb, atoms, bands, arb(0), thr)
    down = -R0[-1].vec[1]
    L, R, W = E.build(km, kb, atoms, bands, down/2, thr)
    if not (W - qb['W']).contains(0) or abs(float((W - qb['W']).mid())) > 1e-20: return 'W mismatch'
    # tight: with down, starting at the row-1 atom (sum (1,0)) or inside rows 3-4 (band elements below pi/2)
    def tight(i, j, lst, has_down):
        e = lst[i]
        if not has_down: return False
        if e.kind == 'atom' and abs(e.mid_lo - float(tm.mid())) < 1e-9: return True          # (1,0), exact
        if e.kind == 'atom' and abs(e.mid_lo - (math.pi/2 - float(tm.mid()))) < 1e-9: return True  # (C, -S2) exact as p+A=2s^2
        if e.kind == 'atom' and abs(e.mid_lo - math.pi/2) < 1e-9: return True               # (cos b, -sin b), exact by (1)
        if e.kind == 'band' and e.mid_lo > math.pi/2 + 1e-9: return True   # row 6 start: |S|^2 <= (cos b - A)^2 + sin^2 b
        if e.kind == 'atom' and e.tags == {'down'}: return True              # row 7 alone: |S| = Rp + rA < 1 (tested)
        return e.kind == 'band' and e.mid_hi < math.pi/2 - 1e-9
    for side, lst in (('L', L), ('R', R)):
        # structure check: the seven rows in the stated order
        ok, why, fams = E.check(lst, arb(1), arb(1), late_upto=tm, skip_family=False, skip=tight)
        if not ok: return f'late {side} {why}'
    # ---- t early on the left (WLOG by mirror symmetry); right early -> row 0, right late -> row 1
    for row, rcode in ((0, 'early'), (1, 'late')):
        p0, q0, u0, v0, T = cw(kb, row); pm0, qm0, um0, vm0, Tm = cw(km, row)
        if any(v < 0 for v in (p0, q0, u0, v0)): return f'neg {row}'
        sel = lambda k, a, b: a if k is km else b
        at = [(lambda k: arb(0), lambda k, a=pm0, b=p0: sel(k, a, b), 'p'),
              (lambda k: E.PI, lambda k, a=qm0, b=q0: sel(k, a, b), 'q'),
              (lambda k: arb(0), lambda k, a=um0, b=u0: sel(k, a, b), 'u', (), True),
              (lambda k: E.PI, lambda k, a=vm0, b=v0: sel(k, a, b), 'v', (), True)]
        L, R, W = E.build(km, kb, at, [], T, thr)
        okL, why, _ = E.check(L, W, qb['L'], early_from=tm, skip_family=False)
        if not okL: return f'early row{row} L {why}'
        kw = dict(early_from=tm) if rcode == 'early' else dict(late_upto=tm)
        okR, why, _ = E.check(R, W, qb['L'], skip_family=False, **kw)
        if not okR: return f'early row{row} R {why}'
    return 'ok'

def run(lo=4682, hi=4965, sub=2, maxdepth=6):
    prog = json.load(open(PROG)) if os.path.exists(PROG) else {}
    for th in range(lo, hi):
        if str(th) in prog: continue
        stack = [(max(mpf(th)/10000 + mpf(j)/(10000*sub), mpf('0.46822')), min(mpf(th)/10000 + mpf(j+1)/(10000*sub), mpf('0.49649901103')), 0) for j in range(sub)]
        nbox, fails = 0, []
        while stack:
            k0, k1, d = stack.pop()
            res = lower_box(k0, k1)
            if res == 'ok': nbox += 1
            elif d < maxdepth: stack += [(k0, (k0+k1)/2, d+1), ((k0+k1)/2, k1, d+1)]
            else: fails.append((float(k0), float(k1), res))
        prog[str(th)] = dict(boxes=nbox, fails=fails); json.dump(prog, open(PROG, 'w'), indent=0)
        print(th, nbox, fails[:2], flush=True)
    print('relaxed endpoints', len(E.RELAXED))

if __name__ == '__main__':
    if sys.argv[1:2] == ['status']:
        prog = json.load(open(PROG)) if os.path.exists(PROG) else {}
        print(len(prog), 'of 283 units of 1e-4 done; boxes', sum(v['boxes'] for v in prog.values()),
              '; fails', sum(len(v['fails']) for v in prog.values()))
    elif sys.argv[1:2] == ['one']:
        print(lower_box(mpf(sys.argv[2]), mpf(sys.argv[3])))
    else:
        run(*(int(a) for a in sys.argv[1:]))
