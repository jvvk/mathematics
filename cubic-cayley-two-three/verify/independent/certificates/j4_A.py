#!/usr/bin/env python3
"""J4 independent check, Theorem A (built from parts/A.tex text only).

1. code/r1/cuts.json: 45 rectangle certificates (finite rectangle lemma).
2. code/r1/small.txt: 17 small-cover Hamilton walks.
"""

import json
import sys
from collections import defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

CODE = Path(__file__).resolve().parents[2] / "r1"
FAIL: list[str] = []


def fail(msg: str) -> None:
    FAIL.append(msg)
    print("FAIL", msg)


def check_cut(key: str, cuts: list[int]) -> tuple[bool, str]:
    w, h, s, p = (int(ch) for ch in key)
    root = s == 0
    k = 20 if (root and w == h == 3) else 16
    cols: list[tuple[int, int]] = [(i, j) for i in range(w) for j in range(h)]
    nnew = len(cols)
    if s == 1:
        cols += [(-1, 0), (-1, 1)]
    elif s == 2:
        cols += [(0, -1), (1, -1)]
    colidx = {c: l for l, c in enumerate(cols)}
    nv = k * len(cols)
    adj: dict[int, set[int]] = defaultdict(set)

    def add(a: int, b: int) -> None:
        if b in adj[a]:
            raise ValueError(f"duplicate edge {a}-{b}")
        adj[a].add(b)
        adj[b].add(a)

    for l in range(len(cols)):
        for n in range(k - 1):
            add(k * l + n, k * l + n + 1)
    closing = []
    for l in range(nnew):
        add(k * l + k - 1, k * l)
        closing.append((k * l + k - 1, k * l))
    # deletions
    ends = set()
    for u in cuts:
        if not (0 <= u < nv) or u % k == k - 1:
            return False, f"deleted edge {u},{u + 1} not inside a column"
        if u in ends or u + 1 in ends:
            return False, f"deleted edges not disjoint at {u}"
        ends.update((u, u + 1))
        adj[u].discard(u + 1)
        adj[u + 1].discard(u)
    # closing edges must survive (they cannot be deleted by the range test, re-assert)
    for a, b in closing:
        if b not in adj[a]:
            return False, "closing edge removed"
    disp = {0: ((1, 0), 2), 1: ((0, 1), 2), 2: ((-1, 0), -2), 3: ((0, -1), -2)}
    inserted = set()
    for e in sorted(ends):
        l, n = divmod(e, k)
        (di, dj), dl = disp[n % 4]
        ci, cj = cols[l]
        tgt = (ci + di, cj + dj)
        if tgt not in colidx or not (0 <= n + dl < k):
            return False, f"mate of {e} absent"
        mate = k * colidx[tgt] + n + dl
        if mate not in ends:
            return False, f"mate {mate} of {e} is not a deleted endpoint"
        pair = (min(e, mate), max(e, mate))
        if pair not in inserted:
            inserted.add(pair)
            add(*pair)
    old_ends: list[int] = []
    if not root:
        for l in (nnew, nnew + 1):
            old_ends += [k * l, k * l + k - 1]
    for v in range(nv):
        want = 1 if v in old_ends else 2
        if len(adj[v]) != want:
            return False, f"degree of {v} is {len(adj[v])}, want {want}"
    seen = [False] * nv
    comps: list[list[int]] = []
    for v0 in range(nv):
        if seen[v0]:
            continue
        stack = [v0]
        seen[v0] = True
        comp = []
        while stack:
            v = stack.pop()
            comp.append(v)
            for x in adj[v]:
                if not seen[x]:
                    seen[x] = True
                    stack.append(x)
        comps.append(comp)
    if root:
        if len(comps) != 1:
            return False, f"root has {len(comps)} components"
        return True, f"root k={k} cycle {nv}, {len(cuts)} cuts"
    if len(comps) != 2:
        return False, f"attachment has {len(comps)} components"
    pairs = set()
    for comp in comps:
        es = sorted(old_ends.index(v) for v in comp if v in old_ends)
        if len(es) != 2:
            return False, "component without exactly two old ends"
        pairs.add(tuple(es))
    want = {0: {(0, 3), (1, 2)}, 1: {(0, 2), (1, 3)}}[p]
    if pairs != want:
        return False, f"matching {pairs} != M{p}"
    return True, f"attach side {s} M{p}, {len(cuts)} cuts"


def check_cuts() -> None:
    data = json.loads((CODE / "cuts.json").read_text())
    required = {f"{w}{h}00" for w in range(3, 6) for h in range(3, 6)}
    required |= {
        f"{w}{h}{s}{p}"
        for w in range(3, 6)
        for h in range(3, 6)
        for s in (1, 2)
        for p in (0, 1)
    }
    if set(data) != required:
        fail(
            f"cuts.json keys differ from required: extra {set(data) - required} missing {required - set(data)}"
        )
    ok = 0
    for key in sorted(data):
        good, msg = check_cut(key, data[key])
        print("cut", key, "PASS" if good else "FAIL", msg)
        if good:
            ok += 1
        else:
            fail(f"cut {key}: {msg}")
    print(f"rectangle certificates passing: {ok} of {len(data)} (paper: 45)")
    if ok != 45:
        fail("rectangle count != 45")


VOLT = {  # doubled (z,c,d) coordinates; oriented edges of K4
    (3, 0): (2, 0, 0),
    (0, 2): (-1, -1, 1),
    (1, 3): (-1, 1, 1),
    (0, 1): (0, 0, 0),
    (1, 2): (0, 0, 0),
    (2, 3): (0, 0, 0),
}


def volt(a: int, b: int) -> tuple[int, int, int]:
    if (a, b) in VOLT:
        return VOLT[(a, b)]
    x = VOLT[(b, a)]
    return (-x[0], -x[1], -x[2])


def norm(c: tuple[int, int, int], m: int, typ: str) -> tuple[int, int, int]:
    c0, c1, c2 = (x % (2 * m) for x in c)
    if typ == "B" and c0 >= m:
        c0, c1, c2 = c0 + m, c1 + m, c2 + m
    if typ == "F":
        if c0 >= m:
            c0, c2 = c0 + m, c2 + m
        c1 %= 2 * m
        if c1 >= m:
            c1, c2 = c1 + m, c2 + m
    return (c0 % (2 * m), c1 % (2 * m), c2 % (2 * m))


def check_small() -> None:
    lines = [
        ln.split() for ln in (CODE / "small.txt").read_text().splitlines() if ln.strip()
    ]
    size = {"P": 8, "B": 4, "F": 2}
    seen_cases = set()
    ok = 0
    for m_s, typ, word in lines:
        m = int(m_s)
        seen_cases.add((m, typ))
        if typ == "F" and m % 2:
            fail(f"small {m}{typ}: F with odd m")
            continue
        want = size[typ] * m**3
        cur = (0, (0, 0, 0))
        visited = set()
        good = True
        for ch in word:
            r = int(ch)
            if cur in visited:
                good = False
                fail(f"small {m}{typ}: repeated vertex {cur}")
                break
            visited.add(cur)
            if r == cur[0] or not (0 <= r <= 3):
                good = False
                fail(f"small {m}{typ}: step {cur[0]}->{r} not an edge")
                break
            v = volt(cur[0], r)
            c = tuple(cur[1][i] + v[i] for i in range(3))
            cur = (r, norm(c, m, typ))
        if good and cur != (0, (0, 0, 0)):
            good = False
            fail(f"small {m}{typ}: walk does not close")
        if good and len(word) != want:
            good = False
            fail(f"small {m}{typ}: length {len(word)} != {want}")
        # sanity: total vertex set size by brute force count of normal forms
        if good:
            ok += 1
        print("small", m, typ, len(word), "want", want, "PASS" if good else "FAIL")
    expect = {(m, t) for m in range(1, 8) for t in "PB"} | {(m, "F") for m in (2, 4, 6)}
    if seen_cases != expect:
        fail(f"small cases differ: {seen_cases ^ expect}")
    # independent count of the cover vertex set, to confirm |V(X)| = 4[D:L]
    for m in range(1, 8):
        for typ in "PBF" if m % 2 == 0 else "PB":
            forms = set()
            for a in range(2 * m):
                for b in range(2 * m):
                    for c in range(2 * m):
                        if a % 2 == b % 2 == c % 2:
                            forms.add(norm((a, b, c), m, typ))
            if 4 * len(forms) != size[typ] * m**3:
                fail(f"vertex count mismatch m={m} {typ}: {4 * len(forms)}")
    print(f"small covers passing: {ok} of {len(lines)} (paper: 17)")
    if ok != 17:
        fail("small count != 17")


if __name__ == "__main__":
    check_cuts()
    check_small()
    print("RESULT", "FAIL" if FAIL else "PASS", len(FAIL), "failures")
    sys.exit(1 if FAIL else 0)
