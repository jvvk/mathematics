#!/usr/bin/env python3
"""J4 independent check, Theorem E (built from parts/E.tex text only).

All data tables are parsed from the verbatim blocks and the matrix W of parts/E.tex
(not from code/r5/verify.py), so the check tests the paper as printed.

1. The dodecahedron D, faces, opposite involution, A5 identification and face action.
2. Face basis: formal voltages, opposite faces negative, det of first six = -1,
   integral generation (11x11 dual-tree minor = +-1), K = ker(1,2,2,6,6) mod 8.
3. The four switch words, S, the block C, the 59-entry catalog, the schedule and the
   six block certificates (initial + five attachments)."""

import re
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

_HERE = Path(__file__).resolve()
_CANDS = [_HERE.parents[3] / "parts" / "E.tex", _HERE.parents[3] / "paper" / "parts" / "E.tex",
          _HERE.parents[4] / "paper" / "parts" / "E.tex"]
TEX = next((c for c in _CANDS if c.exists()), _CANDS[0])
FAIL: list[str] = []


def fail(msg: str) -> None:
    FAIL.append(msg)
    print("FAIL", msg)


def det(M):
    M = [[Fraction(x) for x in row] for row in M]
    n = len(M)
    d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n):
                M[r][k] -= f * M[c][k]
    return d


def parse():
    s = TEX.read_text()
    blocks = re.findall(r"\\begin\{verbatim\}(.*?)\\end\{verbatim\}", s, re.DOTALL)
    ints = lambda txt: [int(x) for x in txt.split()]
    mate = ints(blocks[0])
    frows = [ints(ln) for ln in blocks[1].strip().splitlines()]
    faces = []
    for row in frows:
        faces += [row[0:5], row[5:10], row[10:15]]
    perms = [ints(ln) for ln in blocks[2].strip().splitlines()]
    volt = {}
    for ln in blocks[3].strip().splitlines()[1:]:
        v = ints(ln)
        volt[v[0]] = tuple(v[1:])
    words = [ints(ln) for ln in blocks[4].strip().splitlines()]
    Slist = []
    for tok in blocks[5].split():
        vec, i = [], 0
        while i < len(tok):
            if tok[i] == "-":
                vec.append(-1)
            else:
                vec.append(int(tok[i]))
            i += 1
        Slist.append(tuple(vec))
    table = []
    for ln in blocks[6].strip().splitlines()[1:]:
        m = re.match(
            r"\s*(\d)\s+([+-])\s+\(([^)]*)\)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)", ln
        )
        j, sg, tr, ins, oc, l1, l2 = m.groups()
        table.append(
            (
                int(j),
                1 if sg == "+" else -1,
                tuple(int(x) for x in tr.split(",")),
                int(ins),
                int(oc),
                (int(l1), int(l2)),
            )
        )
    seq = ints(blocks[7])
    wm = re.search(r"W=\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", s, re.DOTALL).group(1)
    W = [
        tuple(int(x) for x in r.split("&"))
        for r in wm.strip().split("\\\\")
        if r.strip()
    ]
    opp_m = re.search(r"image list \\\(([\d,]+)\\\)", s)
    opp = [int(x) for x in opp_m.group(1).split(",")]
    return mate, faces, opp, perms, volt, words, Slist, table, seq, W


def pmul(p, q):  # right factor first
    return tuple(p[q[x]] for x in range(len(q)))


def closure(one, gens):
    lst, idx = [one], {one: 0}
    i = 0
    while i < len(lst):
        for g in gens:
            y = pmul(lst[i], g)
            if y not in idx:
                idx[y] = len(lst)
                lst.append(y)
        i += 1
    return lst, idx


def cyc(n, *cs):
    img = list(range(n))
    for c in cs:
        for i, x in enumerate(c):
            img[x] = c[(i + 1) % len(c)]
    return tuple(img)


def canon_face(f):
    k = f.index(min(f))
    return tuple(f[k:] + f[:k])


def part1(mate, faces, opp, perms):
    edges = {frozenset((i, (i + 1) % 20)) for i in range(20)}
    if sorted(mate) != list(range(20)) or any(
        mate[mate[i]] != i or mate[i] == i for i in range(20)
    ):
        fail("mate list is not a fixed-point-free involution")
    chords = {frozenset((i, mate[i])) for i in range(20)}
    if chords & edges or len(chords) != 10:
        fail("chords overlap polygon")
    E = edges | chords
    if len(E) != 30:
        fail("D has != 30 edges")
    # faces
    darts = []
    for f in faces:
        if len(f) != 5:
            fail("face not a pentagon")
        for a, b in zip(f, f[1:] + f[:1]):
            if frozenset((a, b)) not in E:
                fail(f"face edge {a}{b} not an edge")
            darts.append((a, b))
    if len(darts) != 60 or len(set(darts)) != 60:
        fail("directed edges not each used once by the faces")
    if sorted(opp) != list(range(12)) or any(
        opp[opp[i]] != i or opp[i] == i for i in range(12)
    ):
        fail("opposite list not an involution")
    # A5 identification
    e5 = tuple(range(5))
    A5, _ = closure(e5, [cyc(5, (0, 1), (2, 3)), cyc(5, (1, 2, 4))])
    p1, p2 = tuple(perms[0]), tuple(perms[1])
    for p in (p1, p2):
        if sorted(p) != list(range(20)) or any(
            frozenset((p[a], p[b])) not in E for a, b in map(tuple, E)
        ):
            fail("polygon permutation is not an automorphism of D")
    DL, Didx = closure(tuple(range(20)), [p1, p2])
    Aidx = {g: i for i, g in enumerate(A5)}
    if len(A5) != 60 or len(DL) != 60:
        fail(f"list sizes {len(A5)} {len(DL)}")
    else:
        for i in range(60):
            for j in range(60):
                if Aidx[pmul(A5[i], A5[j])] != Didx[pmul(DL[i], DL[j])]:
                    fail("multiplication tables differ")
                    break
    # generating pairs with a^2 = b^3 = 1 in A5: exactly the 120 S5 conjugates of the pair
    from itertools import permutations

    g1, g2 = cyc(5, (0, 1), (2, 3)), cyc(5, (1, 2, 4))
    conj = set()
    for sgm in permutations(range(5)):
        si = tuple(sorted(range(5), key=lambda x: sgm[x]))
        conj.add((pmul(pmul(sgm, g1), si), pmul(pmul(sgm, g2), si)))
    pairs = []
    for a in A5:
        if pmul(a, a) != e5 or a == e5:
            continue
        for b in A5:
            if b == e5 or pmul(b, pmul(b, b)) != e5:
                continue
            if len(closure(e5, [a, b])[0]) == 60:
                pairs.append((a, b))
    print(
        "A5 generating (2,3)-pairs",
        len(pairs),
        "equal to S5 conjugates:",
        set(pairs) == conj,
    )
    if len(pairs) != 120 or set(pairs) != conj:
        fail("generating pairs of A5 != S5 conjugates")
    arcs = {(DL[i][0], DL[i][1]) for i in range(60)}
    if len(arcs) != 60:
        fail("orbit of arc (0,1) is not all 60 arcs")
    if (p1[0], p1[1]) != (1, 0) or p2[0] != 0:
        fail("generator roles on arc (0,1)")
    if pmul(p1, p1) != tuple(range(20)) or pmul(p2, pmul(p2, p2)) != tuple(range(20)):
        fail("orders of polygon permutations")
    # face action
    fidx = {canon_face(f): i for i, f in enumerate(faces)}

    def act(g):
        out = []
        for f in faces:
            c = canon_face([g[x] for x in f])
            if c not in fidx:
                return None
            out.append(fidx[c])
        return out

    acts = []
    for g in DL:
        a = act(g)
        if a is None:
            fail("group element does not map oriented faces to oriented faces")
            return
        acts.append(a)
        if any(a[opp[i]] != opp[a[i]] for i in range(12)):
            fail("opposite involution does not commute with the action")
    if {a[0] for a in acts} != set(range(12)):
        fail("faces not permuted transitively")
    Pst = [a for a in acts if a[0] == 0]
    N = [a for a in acts if a[0] in (0, 6)]
    orb1 = sorted({a[1] for a in Pst})
    fixedP = [i for i in range(12) if all(a[i] == i for a in Pst)]
    print(
        "stabilizer of face 0:",
        len(Pst),
        "fixed faces",
        fixedP,
        "orbit of face 1",
        orb1,
        "normaliser size",
        len(N),
    )
    if len(Pst) != 5 or fixedP != [0, 6] or orb1 != [1, 2, 3, 8, 9]:
        fail("stabiliser P facts")
    other = sorted(set(range(12)) - {0, 6} - set(orb1))
    for a in N:
        if a[0] == 6:
            if a[6] != 0 or sorted(a[i] for i in orb1) != other:
                fail("normaliser coset does not swap faces and orbits")
    if len(N) != 10:
        fail("normaliser order != 10")
    # P normal in N: check N normalises P (as face permutations)
    Pset = {tuple(a) for a in Pst}
    comp = lambda a, b: [a[b[i]] for i in range(12)]
    inv = lambda a: [a.index(i) for i in range(12)]
    for n_ in N:
        for p in Pst:
            if tuple(comp(comp(n_, p), inv(n_))) not in Pset:
                fail("N does not normalise P")
    print("part 1 (D, faces, A5 identification, face action) done")
    return E


def fvolt(a, b, volt, mate):
    z6 = (0,) * 6
    if b == (a + 1) % 20 and a != 19:
        return z6
    if a == (b + 1) % 20 and b != 19:
        return z6
    if (a, b) == (19, 0):
        return (1, 0, 0, 0, 0, 0)
    if (a, b) == (0, 19):
        return (-1, 0, 0, 0, 0, 0)
    if mate[a] == b:
        lo = min(a, b)
        v = volt[lo]
        return v if a == lo else tuple(-x for x in v)
    raise ValueError(f"{a}{b} not an edge")


def part2(mate, faces, opp, volt, W):
    if sorted(volt) != sorted(min(i, mate[i]) for i in range(20) if i < mate[i]):
        fail("voltage table sources are not the 10 chords")
    fv = []
    for f in faces:
        s = [0] * 6
        for a, b in zip(f, f[1:] + f[:1]):
            v = fvolt(a, b, volt, mate)
            s = [s[i] + v[i] for i in range(6)]
        fv.append(tuple(s))
    for i in range(12):
        if fv[opp[i]] != tuple(-x for x in fv[i]):
            fail(f"face {i} and opposite {opp[i]} voltages not negatives")
    d6 = det(fv[:6])
    print("first six face values det", d6)
    if d6 != -1:
        fail("det of first six face values != -1")
    # dual graph and 11x11 minor of the edge-by-face boundary matrix
    Elist = sorted(
        {tuple(sorted((i, (i + 1) % 20))) for i in range(20)}
        | {tuple(sorted((i, mate[i]))) for i in range(20)}
    )
    bd = {e: [0] * 12 for e in Elist}
    for fi, f in enumerate(faces):
        for a, b in zip(f, f[1:] + f[:1]):
            e = tuple(sorted((a, b)))
            bd[e][fi] += 1 if (a, b) == e else -1
    dual = {}
    for e in Elist:
        fs = [i for i in range(12) if bd[e][i] != 0]
        if len(fs) != 2:
            fail("edge not in exactly two faces")
        dual[e] = fs
    # spanning tree of the dual by BFS from face 0
    seen, tree, frontier = {0}, [], [0]
    while frontier:
        nxt = []
        for f in frontier:
            for e in Elist:
                a, b = dual[e]
                for x, y in ((a, b), (b, a)):
                    if x == f and y not in seen:
                        seen.add(y)
                        tree.append(e)
                        nxt.append(y)
        frontier = nxt
    if len(seen) != 12:
        fail("dual graph disconnected")
    for omit in range(12):
        M = [[bd[e][c] for c in range(12) if c != omit] for e in tree]
        if abs(det(M)) != 1:
            fail(f"dual-tree minor omitting face {omit} not unimodular")
    print("dual tree minor: |det| = 1 for every omitted face")
    # K
    dW = det(W)
    dots = [sum(a * b for a, b in zip(w, (1, 2, 2, 6, 6))) % 8 for w in W]
    print("det W", dW, "row dots mod 8", dots)
    if abs(dW) != 8 or any(dots):
        fail("K facts")
    print("part 2 (face basis) done")


# ---------------- part 3: switches and blocks ----------------
def lex(v):
    return tuple(v)


def word_triples(word, volt, mate):
    """Returns list of (col5, x, d) per source, or None on failure."""
    t, c = 0, (0,) * 5
    pos = []  # (t, c) at each source
    arrivals = []  # arrival (t, c, vertex) of chord from each source
    L = len(word)
    for i, s in enumerate(word):
        pos.append((t, c))
        m = mate[s]
        v = fvolt(s, m, volt, mate)
        t, c = t + v[0], tuple(c[k] + v[k + 1] for k in range(5))
        arrivals.append((t, c, m))
        nxt = word[(i + 1) % L]
        if nxt == (m + 1) % 20:
            if m == 19:
                t += 1
        elif nxt == (m - 1) % 20:
            if m == 0:
                t -= 1
        else:
            return None, "polygon step missing"
    if (t, c) != (0, (0,) * 5):
        return None, "word does not return to zero"
    cols = [p[1] for p in pos]
    if len(set(cols)) != L:
        return None, "columns not distinct"
    trip = []
    for i, s in enumerate(word):
        ti, ci = pos[i]
        at, ac, am = arrivals[(i - 1) % L]
        if ac != ci:
            return None, "arrival column mismatch"
        x = 20 * ti + s
        arr = 20 * at + am
        d = arr - x
        if d not in (1, -1):
            return None, "d not +-1"
        trip.append((ci, x, d))
    return trip, ""


def part3(mate, volt, words, Slist, table, seq, W):
    trips = []
    for wi, w in enumerate(words):
        tr, msg = word_triples(w, volt, mate)
        if tr is None:
            fail(f"word {wi}: {msg}")
            return
        trips.append(tr)
    print("switch words verified:", len(trips))
    cols2 = sorted(lex(c) for c, _, _ in trips[2])
    mn = cols2[0]
    S = sorted(tuple(a - b for a, b in zip(c, mn)) for c in cols2)
    print("S from word 2:", S == sorted(Slist), S)
    if S != sorted(Slist) or Slist != sorted(Slist):
        fail("S differs from word 2 columns (or listed S not in lexicographic order)")
    res = sorted(sum(a * b for a, b in zip(s, (1, 2, 2, 6, 6))) % 8 for s in Slist)
    if res != list(range(8)):
        fail("S does not realise eight residues mod K")
    # block C, numbered bits-lexicographic (e0 most significant), s fastest in listed order
    C = []
    for bits in product((0, 1), repeat=5):
        for s in Slist:
            C.append(
                tuple(s[k] + sum(bits[i] * W[i][k] for i in range(5)) for k in range(5))
            )
    Cidx = {v: i for i, v in enumerate(C)}
    if len(Cidx) != 256:
        fail("C has repeated columns")
    # transversal of 2K: coefficients in W-basis (denominator 8) mod 2
    Wt = [[Fraction(W[i][k]) for i in range(5)] for k in range(5)]  # columns are w_i

    def coeffs(v):
        # solve sum a_i w_i = v
        A = [row[:] + [Fraction(v[k])] for k, row in enumerate(Wt)]
        n = 5
        for c in range(n):
            p = next(r for r in range(c, n) if A[r][c] != 0)
            A[c], A[p] = A[p], A[c]
            for r in range(n):
                if r != c and A[r][c] != 0:
                    f = A[r][c] / A[c][c]
                    A[r] = [A[r][k] - f * A[c][k] for k in range(n + 1)]
        return [A[i][n] / A[i][i] for i in range(n)]

    classes = set()
    for v in C:
        a = coeffs(v)
        classes.add(tuple((x * 8) % 16 for x in a))  # class of v modulo 2K
        if any((x * 8).denominator != 1 for x in a):
            fail("non-integral 8*coefficient")
    print("C transversal of 2K:", len(classes) == 256)
    if len(classes) != 256:
        fail("C is not a transversal of 2K")
    # catalog
    catalog = []
    for wi, tr in enumerate(trips):
        least = min(lex(c) for c, _, _ in tr)
        for target in range(256):
            T = tuple(a - b for a, b in zip(C[target], least))
            moved = [tuple(a + b for a, b in zip(c, T)) for c, _, _ in tr]
            if all(m in Cidx for m in moved):
                catalog.append([(m, x, d) for m, (_, x, d) in zip(moved, tr)])
    print("catalog entries", len(catalog), "(paper: 59)")
    if len(catalog) != 59:
        fail("catalog size != 59")
        return
    ports = [(oc, lv) for (_, _, _, _, oc, lv) in table]
    if len({oc for oc, _ in ports}) != 5:
        fail("old ports not in distinct columns")
    results = []
    for case in [None] + table:
        plist = [catalog[i] for i in seq]
        old_vec = None
        if case is not None:
            j, sg, trv, ins, oc, lv = case
            offset = tuple(2 * sg * x for x in W[j])
            extra = [
                (tuple(a + b for a, b in zip(c, trv)), x, d) for c, x, d in trips[2]
            ]
            plist = plist[:ins] + [extra] + plist[ins:]
            old_vec = tuple(a + b for a, b in zip(C[oc], offset))
        ok, msg = run_case(plist, Cidx, C, ports, case, old_vec, volt, mate)
        name = "initial" if case is None else f"attach j={case[0]}"
        print(f"block certificate {name}: {'PASS' if ok else 'FAIL'} {msg}")
        if not ok:
            fail(f"block certificate {name}: {msg}")
        results.append(ok)
    print(f"block certificates passing: {sum(results)} of {len(results)} (paper: six)")


def run_case(plist, Cidx, C, ports, case, old_vec, volt, mate):
    Ecut = {}
    cuts = []  # list of placements with shifted triples
    for pl in plist:
        k = max(1 + (Ecut.get(c, -1) - min(x, x + d)) // 20 for c, x, d in pl)
        shifted = []
        for c, x, d in pl:
            X = x + 20 * k
            lo, hi = min(X, X + d), max(X, X + d)
            if lo <= Ecut.get(c, -1):
                return False, "cut not strictly after earlier cuts"
            if lo < 0 or hi > 279:
                return False, f"level out of range {lo},{hi}"
            shifted.append((c, X, d))
        for c, X, d in shifted:
            Ecut[c] = max(X, X + d)
        cuts.append(shifted)
    colset = {c for pl in cuts for c, _, _ in pl}
    inside = [c for c in colset if c in Cidx]
    outside = [c for c in colset if c not in Cidx]
    if len(inside) != 256:
        return False, f"only {len(inside)} new columns used"
    if case is None and outside:
        return False, "initial cycle uses a column outside C"
    if case is not None:
        ncut_out = sum(1 for pl in cuts for c, _, _ in pl if c not in Cidx)
        if outside != [old_vec] or ncut_out != 1:
            return (
                False,
                f"outside columns {outside}, expected the old column; cuts outside {ncut_out}",
            )
        lv = [(X, X + d) for pl in cuts for c, X, d in pl if c == old_vec][0]
        if tuple(sorted(lv)) != tuple(sorted(case[5])):
            return False, f"old cut levels {sorted(lv)} != {case[5]}"
    # ports untouched
    endpoints = {}
    for pl in cuts:
        for c, X, d in pl:
            if c in Cidx:
                endpoints.setdefault(Cidx[c], set()).update((X, X + d))
    for oc, lv in ports:
        if set(lv) & endpoints.get(oc, set()):
            return False, f"port {oc} {lv} touched"
        if abs(lv[0] - lv[1]) != 1:
            return False, "port is not a column edge"
    # chords: check mate and formal voltage
    vecs = {}
    adj = {}
    allcols = sorted(colset)
    cid = {c: i for i, c in enumerate(allcols)}
    nv = 280 * len(allcols)
    for c in allcols:
        b = 280 * cid[c]
        for l in range(280):
            adj.setdefault(b + l, set()).add(b + (l + 1) % 280)
            adj.setdefault(b + (l + 1) % 280, set()).add(b + l)
    for pl in cuts:
        L = len(pl)
        for i, (c, X, d) in enumerate(pl):
            a, b = 280 * cid[c] + X, 280 * cid[c] + X + d
            if b not in adj[a]:
                return False, "deleted edge absent"
            adj[a].discard(b)
            adj[b].discard(a)
    for pl in cuts:
        L = len(pl)
        for i, (c, X, d) in enumerate(pl):
            c2, X2, d2 = pl[(i + 1) % L]
            Y = X2 + d2
            if mate[X % 20] != Y % 20:
                return False, "chord endpoints are not mates"
            v = fvolt(X % 20, Y % 20, volt, mate)
            want = (Y // 20 - X // 20,) + tuple(p - q for p, q in zip(c2, c))
            if v != want:
                return False, "chord voltage mismatch"
            a, b = 280 * cid[c] + X, 280 * cid[c2] + Y
            if b in adj[a]:
                return False, "inserted chord not new"
            adj[a].add(b)
            adj[b].add(a)
    if any(len(adj[v]) != 2 for v in range(nv)):
        return False, "degree != 2"
    prev, cur, steps = None, 0, 0
    while True:
        nb = [y for y in adj[cur] if y != prev]
        nxt = nb[0] if prev is not None else min(adj[cur])
        prev, cur = cur, nxt
        steps += 1
        if cur == 0:
            break
        if steps > nv:
            return False, "no return"
    if steps != nv:
        return False, f"cycle covers {steps} of {nv}"
    return (
        True,
        f"one cycle on {nv} vertices ({len(allcols)} columns, {len(plist)} switches)",
    )


if __name__ == "__main__":
    mate, faces, opp, perms, volt, words, Slist, table, seq, W = parse()
    print(
        f"parsed: {len(faces)} faces, {len(words)} words, {len(table)} table rows, sequence length {len(seq)}"
    )
    part1(mate, faces, opp, perms)
    part2(mate, faces, opp, volt, W)
    part3(mate, volt, words, Slist, table, seq, W)
    print("RESULT", "FAIL" if FAIL else "PASS", len(FAIL), "failures")
    sys.exit(1 if FAIL else 0)
