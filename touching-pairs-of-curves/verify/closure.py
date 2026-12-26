"""Second, independent all-dimensions closure for the construction of the paper (no code shared with certificate.py).

Reads four lexicographically increasing binary strings column by column. The state records, for each of the
six pairs, the pair-type information so far, and for each of the four triples the Glushkov-NFA state sets of
the three exception expressions on the word of non-constant columns. The reachable state set is closed under
appending a column, so it covers every increasing quadruple of every length. For every reachable state with
four distinct strings the four-arc diagram is built and checked: meeting orders transitive, genus 0.
Together with the four-label lemma this proves sphericity of the full diagram for every d.
"""

from __future__ import annotations

import json
import sys
from collections import deque
from itertools import combinations

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

TABLE = dict(
    zip(
        ["000", "001", "002", "011", "021", "100", "102", "110", "111", "112", "120", "122", "200", "201", "202", "211", "221"],
        ["001", "100", "001", "100", "100", "001", "001", "111", "111", "111", "110", "011", "001", "100", "001", "100", "100"],
    )
)
EXC = {
    "100": ("1[16]*(12|63)[25]*5", "110"),
    "111": ("3[34]*(35|41)[16]*6", "000"),
    "120": ("35[25]*5", "011"),
}


# ---- tiny Glushkov construction for the regex fragment used: literals, [..], (..|..), postfix * ----
def parse(rx: str):
    pos = 0

    def seq():
        nonlocal pos
        items = []
        while pos < len(rx) and rx[pos] not in "|)":
            items.append(atom())
        return ("seq", items)

    def atom():
        nonlocal pos
        c = rx[pos]
        if c == "[":
            end = rx.index("]", pos)
            node = ("set", frozenset(rx[pos + 1 : end]))
            pos = end + 1
        elif c == "(":
            pos += 1
            alts = [seq()]
            while rx[pos] == "|":
                pos += 1
                alts.append(seq())
            assert rx[pos] == ")"
            pos += 1
            node = ("alt", alts)
        else:
            node = ("set", frozenset(c))
            pos += 1
        if pos < len(rx) and rx[pos] == "*":
            pos += 1
            node = ("star", node)
        return node

    tree = seq()
    assert pos == len(rx)
    return tree


class Glushkov:
    def __init__(self, rx: str):
        self.sym: list[frozenset] = []
        self.follow: dict[int, set[int]] = {}
        nullable, first, last = self._build(parse(rx))
        self.first, self.last, self.nullable = first, last, nullable

    def _build(self, node):
        kind = node[0]
        if kind == "set":
            i = len(self.sym)
            self.sym.append(node[1])
            self.follow[i] = set()
            return False, {i}, {i}
        if kind == "star":
            n, f, l = self._build(node[1])
            for a in l:
                self.follow[a] |= f
            return True, f, l
        if kind == "alt":
            res = [self._build(x) for x in node[1]]
            return (
                any(r[0] for r in res),
                set().union(*[r[1] for r in res]),
                set().union(*[r[2] for r in res]),
            )
        # seq
        nullable, first, last = True, set(), set()
        for x in node[1]:
            n, f, l = self._build(x)
            for a in last:
                self.follow[a] |= f
            if nullable:
                first |= f
            last = (last | l) if n else l
            nullable = nullable and n
        return nullable, first, last

    def start(self):
        return frozenset({-1})

    def step(self, S: frozenset, c: str) -> frozenset:
        out = set()
        for s in S:
            cand = self.first if s == -1 else self.follow[s]
            out |= {p for p in cand if c in self.sym[p]}
        return frozenset(out)

    def accepts(self, S: frozenset) -> bool:
        return any(s in self.last for s in S if s != -1) or (-1 in S and self.nullable)


AUT = {p: Glushkov(rx) for p, (rx, _) in EXC.items()}
PAIRS = list(combinations(range(4), 2))
TRIPLES = list(combinations(range(4), 3))
EXC_KEYS = sorted(EXC)


def genus_ok(types: dict, outs: dict, keep: list | None = None) -> bool:
    """Four arcs 0<1<2<3: transitivity of meeting orders and genus 0 of the diagram."""
    n = 4
    rank = [[0] * n for _ in range(n)]
    for (i, j, k), (a, b, c) in outs.items():
        if a == "1":
            rank[i][k] += 1
        else:
            rank[i][j] += 1
        if b == "1":
            rank[j][k] += 1
        else:
            rank[j][i] += 1
        if c == "1":
            rank[k][j] += 1
        else:
            rank[k][i] += 1
    order = []
    for x in range(n):
        others = [y for y in range(n) if y != x]
        if sorted(rank[x][y] for y in others) != list(range(n - 1)):
            return False
        order.append(sorted(others, key=lambda y: rank[x][y]))
    if keep is not None:
        keep.append(tuple(tuple(o) for o in order))
    mate, rot = {}, {}
    V = lambda x, y: ("v", min(x, y), max(x, y))
    for x in range(n):
        path = ["O"] + [V(x, y) for y in order[x]] + [("e", x)]
        for s in range(len(path) - 1):
            du, dw = (path[s], x, "out"), (path[s + 1], x, "in")
            mate[du] = dw
            mate[dw] = du
    rot["O"] = [("O", x, "out") for x in range(n)]
    for x in range(n):
        rot[("e", x)] = [(("e", x), x, "in")]
    for (i, j), ty in types.items():
        v = ("v", i, j)
        h = {0: (v, i, "in"), 1: (v, j, "in"), 2: (v, i, "out"), 3: (v, j, "out")}
        rot[v] = [h[int(c)] for c in {"2": "0132", "0": "0123", "1": "0321"}[ty]]
    nxt = {}
    for ds in rot.values():
        for a in range(len(ds)):
            nxt[ds[a]] = ds[(a + 1) % len(ds)]
    seen, faces = set(), 0
    for st in mate:
        if st in seen:
            continue
        faces += 1
        h = st
        while h not in seen:
            seen.add(h)
            h = nxt[mate[h]]
    q = 6
    return (1 + n + q) - len(mate) // 2 + faces == 2


def main() -> set:
    # pair symbol: '-' equal so far; '2' exactly one difference (first diff was 01); '0'/'1' >= 2 diffs,
    # last differing column 01 / 10.
    start = (
        tuple("-" for _ in PAIRS),
        tuple(tuple(AUT[p].start() for p in EXC_KEYS) for _ in TRIPLES),
    )
    seen = {start: 0}
    queue = deque([start])
    checked = 0
    bad = 0
    maxlen = 0
    diagrams = set()
    while queue:
        st = queue.popleft()
        L = seen[st]
        maxlen = max(maxlen, L)
        psym, tst = st
        if all(s != "-" for s in psym):
            types = {pr: s for pr, s in zip(PAIRS, psym)}
            outs = {}
            for (i, j, k), states in zip(TRIPLES, tst):
                p = types[i, j] + types[i, k] + types[j, k]
                o = TABLE.get(p)
                if o is None:
                    bad += 1
                    break
                if p in EXC and AUT[p].accepts(states[EXC_KEYS.index(p)]):
                    o = EXC[p][1]
                outs[i, j, k] = o
            else:
                checked += 1
                keep: list = []
                if not genus_ok(types, outs, keep):
                    bad += 1
                else:
                    diagrams.add(("".join(psym), keep[0]))
        for col in range(16):
            b = [(col >> (3 - r)) & 1 for r in range(4)]
            new_p = []
            ok = True
            for (i, j), s in zip(PAIRS, psym):
                if b[i] == b[j]:
                    new_p.append(s)
                elif s == "-":
                    if (b[i], b[j]) == (1, 0):
                        ok = False
                        break
                    new_p.append("2")
                else:
                    new_p.append(str(b[i]))  # column 01 -> '0', 10 -> '1'
            if not ok:
                continue
            new_t = []
            for (i, j, k), states in zip(TRIPLES, tst):
                x, y, z = b[i], b[j], b[k]
                if x == y == z:
                    new_t.append(states)
                else:
                    c = str(4 * x + 2 * y + z)
                    new_t.append(
                        tuple(AUT[p].step(S, c) for p, S in zip(EXC_KEYS, states))
                    )
            ns = (tuple(new_p), tuple(new_t))
            if ns not in seen:
                seen[ns] = L + 1
                queue.append(ns)
    print(
        f"reachable states {len(seen)}; max shortest length {maxlen}; distinct-quadruple states checked "
        f"{checked}; distinct diagrams {len(diagrams)}; failures {bad}"
    )
    assert bad == 0, f"{bad} failing states"
    assert (len(seen), maxlen, checked, len(diagrams)) == (533, 6, 448, 246)
    if len(sys.argv) > 1 and __name__ == "__main__":
        json.dump(sorted([p, [list(o) for o in O]] for p, O in diagrams), open(sys.argv[1], "w"))
    return diagrams


if __name__ == "__main__":
    main()
