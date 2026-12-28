"""Independent check of the finite estimates for cube-free words (Proposition 7 of the paper). Shares no code with the Lean proof.
States are the proper prefixes of the minimal cubes, in order of length. Exact integers throughout, except that the inequalities
in (c) are first screened in floating point and every near case is redone exactly. Needs numpy; about a minute."""
import multiprocessing as mp
import sys
from fractions import Fraction as F
import numpy as np

LAM = F(145758, 100000)
BIG = 10 ** 60


def has_cube(s, pmax):
    n = len(s)
    for p in range(1, min(pmax, n // 3) + 1):
        run = 0
        for i in range(p, n):
            run = run + 1 if s[i] == s[i - p] else 0
            if run == 2 * p:
                return True
    return False


def minimal_cubes(P):
    """cubes uuu, |u| <= P, all of whose proper factors are cube-free"""
    out, level = [], [""]
    for p in range(1, P + 1):
        level = [u + c for u in level for c in "01" if not has_cube(u + c, p)]
        out += [3 * u for u in level if not has_cube((3 * u)[1:], p) and not has_cube((3 * u)[:-1], p)]
    return out


class Machine:
    def __init__(self, P):
        cubes = set(minimal_cubes(P))
        pre = sorted({c[:k] for c in cubes for k in range(len(c))}, key=lambda s: (len(s), s))
        self.id = {s: i for i, s in enumerate(pre)}
        n = len(pre)
        self.n, self.dead, self.words = n, n, pre
        link = [0] * n
        nxt = np.full((n + 1, 2), n, dtype=np.int64)
        for i, s in enumerate(pre):          # shorter states first, so link[i] is finished
            for c in (0, 1):
                t = s + "01"[c]
                if t in cubes:
                    continue                 # stays dead
                j = self.id.get(t)
                if j is None:
                    nxt[i, c] = nxt[link[i], c] if s else 0
                else:
                    nxt[i, c] = j
                    link[j] = int(nxt[link[i], c]) if s else 0
                    assert link[j] != n, "proper suffix is a cube"
        self.next, self.cubes = nxt, len(cubes)

    def step(self, v):
        w = v[self.next[:, 0]] + v[self.next[:, 1]]
        w[self.dead] = 0
        return w

    def count100(self):
        v = np.ones(self.n + 1, dtype=np.int64); v[self.dead] = 0
        for _ in range(100):
            v = self.step(v)
            assert v.max() < 2 ** 61
        return v


def at_least(x, c, y, d):
    """all x*c >= y*d for integer arrays x, y and Python integers c, d"""
    a, b = x.astype(float) * float(c), y.astype(float) * float(d)
    near = np.nonzero(a < b * (1 + 1e-9))[0]
    return all(int(x[k]) * c >= int(y[k]) * d for k in near), len(near)


def start():
    A = Machine(13); f = A.count100()
    return A, f, int(f[0])


def growth():
    """Proposition (b), exact integers"""
    A, f, E0 = start()
    print("P=13:", A.cubes, "cubes,", A.n, "states, E100 =", E0)
    q = np.array([20 * int(x) >= 3 * E0 for x in f[:-1]])
    print("states with f >= 0.15:", q.sum())
    nx = A.next.tolist(); v = [1] * A.n + [0]; fl = [int(x) for x in f]; idx = np.nonzero(q)[0].tolist()
    num, den, worst_up, worst_lo, worst_all = 1, 1, 0.0, 9.9, 0.0
    for h in range(501):
        lo, up = num * BIG // (den * E0), -(-num * BIG // (den * E0))      # lam^h / E0, rounded both ways
        r = [(v[i], fl[i]) for i in idx]
        c = 3 if h >= 12 else 20
        assert all(a * BIG <= c * lo * b for a, b in r)
        unit = float(F(den * E0, num))
        top = max(a / b for a, b in r) * unit
        worst_all = max(worst_all, top)
        if h >= 12:
            worst_up = max(worst_up, top)
        if h >= 100:
            assert all(10 * a * BIG >= 28 * up * b for a, b in r)
            worst_lo = min(worst_lo, min(a / b for a, b in r) * unit)
        v = [v[a] + v[b] for a, b in nx[:-1]] + [0]
        num *= LAM.numerator; den *= LAM.denominator
    print(f"(b) ok: E_h/(f lam^h) <= {worst_all:.4f} for all h, <= {worst_up:.4f} for h >= 12, >= {worst_lo:.4f} for h >= 100")


def joining():
    """Proposition (c)"""
    A, f, E0 = start()
    active, near = 0, 0
    for lo in range(0, A.n, 512):
        cols = np.arange(lo, min(lo + 512, A.n))
        M = np.zeros((A.n + 1, len(cols)), dtype=np.int64); M[cols, np.arange(len(cols))] = 1
        for _ in range(100):
            M = M[A.next[:, 0]] + M[A.next[:, 1]]; M[A.dead] = 0
        for k in np.nonzero(M[0])[0]:
            active += 1
            ok, c = at_least(M[:-1, k], 100 * E0, f[:-1], 99 * int(M[0, k])); near += c
            assert ok
    print("(c) ok:", active, "targets,", near, "near cases redone exactly")


def places():
    """Proposition (a)"""
    A, f, E0 = start()
    B = Machine(23); e = B.count100()
    print("P=23:", B.cubes, "cubes,", B.n, "states")
    small = np.zeros(B.n + 1, dtype=np.int64)          # longest suffix that is a state of A
    maxlen = 38
    for i, s in enumerate(B.words):
        s = s[-maxlen:]
        while s not in A.id:
            s = s[1:]
        small[i] = A.id[s]
    fs = f[small]
    good = np.array([20 * int(x) >= 3 * E0 and 100 * int(y) >= 99 * int(x) for x, y in zip(fs[:-1], e[:-1])] + [False])
    gain0, gain1 = good[B.next[:, 1]].astype(np.int64), good[B.next[:, 0]].astype(np.int64)
    c = np.zeros(B.n + 1, dtype=np.int64); c[B.dead] = 10 ** 6
    for _ in range(120):
        c = np.minimum(gain0 + c[B.next[:, 0]], gain1 + c[B.next[:, 1]]); c[B.dead] = 10 ** 6
    print("(a): least number of good positions in 120 =", c.min()); assert c.min() >= 45


if __name__ == "__main__":
    jobs = [mp.Process(target=t) for t in (growth, joining, places)]
    for j in jobs:
        j.start()
    for j in jobs:
        j.join()
    if any(j.exitcode for j in jobs):
        sys.exit("FAILED")
    print("OK")
