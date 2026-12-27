"""Checks the explicit data printed in the paper against Rules 1-3 (as implemented in full_diagrams.py).

Worked example of Section 3 (w = 1125, output 110); Example 3.1 (d = 2: words p, outputs, meeting orders);
Table 3 (meeting orders of D_3, touchings underlined); Corollary 1.2 (touching pairs among the first n labels
equal sum of binary digit sums, and that sum is at least n log2(n) / 4, with equality to n log2(n) / 2 at
powers of two). Limits: the count identity is checked for d <= 6 and the bound for n <= 20000; both are proved in
the paper for all n. Also checks that Tables 1 and 2 as printed in paper/touching.tex equal the implemented rules.
"""
from __future__ import annotations

import math
import re
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certificate as K  # noqa: E402
import closure as C  # noqa: E402
import full_diagrams as F  # noqa: E402
from restrictions import full  # noqa: E402

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

# Tables 1 and 2 as printed in the paper, against all three implementations
TEX = (Path(__file__).resolve().parent.parent / "paper" / "touching.tex").read_text()
row = lambda key: re.search(r"^\$" + key + r"\$ & (.*?)\\\\$", TEX, re.M).group(1).replace(" ", "").split("&")
table1 = dict(zip(row("p"), row("abc")))
table2 = {m[0]: (m[1], m[2]) for m in re.findall(r"^\$(\d{3})\$ & \\texttt\{(.*?)\} & \$(\d{3})\$", TEX, re.M)}
assert len(table1) == 17 and len(table2) == 3
assert table1 == F.TABLE == C.TABLE == K.BASE
assert table2 == {k: (rx.pattern, o) for k, (rx, o) in F.EXC.items()} == C.EXC
assert {k: v for k, v in K.SPECIAL} == {k: o for k, (_, o) in table2.items()}
# the certificate's hand-written automata accept exactly the printed regular expressions: product construction
for (key, _), aut in zip(K.SPECIAL, K.AUT):
    nfa = C.AUT[key]
    seen, todo = set(), [("s", nfa.start())]
    while todo:
        st, S = todo.pop()
        if (st, S) in seen:
            continue
        seen.add((st, S))
        assert (st == "Y") == nfa.accepts(S), (key, st, S)
        todo += [(aut.get(st, "......")[int(c) - 1], nfa.step(S, c)) for c in "123456"]
print("the certificate's three automata accept exactly the printed regular expressions")
print("Tables 1 and 2 as printed equal the rules in full_diagrams.py, closure.py and certificate.py")

t = lambda a, b: F.ptype(a, b)

# worked example: 0001, 0010, 1101
i, j, k = "0001", "0010", "1101"
assert t(i, j) + t(i, k) + t(j, k) == "100" and F.TABLE["100"] == "001"
w = "".join(str(4 * int(x) + 2 * int(y) + int(z)) for x, y, z in zip(i, j, k) if not x == y == z)
assert w == "1125" and F.triple_out(i, j, k, t) == "110"
print("worked example: p = 100, w = 1125, output 110")

# Example 3.1
ex = {("00", "01", "10"): ("221", "100"), ("00", "01", "11"): ("202", "001"),
      ("00", "10", "11"): ("202", "001"), ("01", "10", "11"): ("122", "011")}
for (a, b, c), (p, out) in ex.items():
    assert t(a, b) + t(a, c) + t(b, c) == p and F.triple_out(a, b, c, t) == out
print("Example 3.1: words p and outputs as printed")


def orders(d: int) -> dict[str, list[str]]:
    T, rank = full(d)
    S = [F.bits(x, d) for x in range(1 << d)]
    return {S[x]: [S[y] for y in sorted((y for y in range(1 << d) if y != x), key=lambda y: rank[x][y])]
            for x in range(1 << d)}


assert orders(2) == {"00": ["11", "01", "10"], "01": ["11", "10", "00"], "10": ["01", "11", "00"],
                     "11": ["00", "01", "10"]}
print("Example 3.1: meeting orders as printed")

TABLE3 = """000: 111 011 101 _001 110 _010 _100
001: 111 _011 010 _101 100 110 _000
010: 111 001 _011 101 _110 100 _000
011: _111 100 101 110 000 _001 _010
100: 011 111 001 _101 010 _110 _000
101: 011 _111 110 000 010 _001 _100
110: 011 101 _111 001 000 _010 _100
111: 000 001 010 _011 100 _101 _110"""
O3 = orders(3)
for line in TABLE3.splitlines():
    x, rest = line.split(": ")
    items = rest.split()
    assert [s.lstrip("_") for s in items] == O3[x], x
    for s in items:
        y = s.lstrip("_")
        assert s.startswith("_") == (sum(u != v for u, v in zip(x, y)) == 1)
print("Table 3: meeting orders of D_3 and underlined touchings as printed")

s = lambda m: bin(m).count("1")
for d in range(2, 7):
    T, _ = full(d)
    for n in range(2, (1 << d) + 1):
        touching = sum(1 for (a, b), ty in T.items() if b < n and ty == "2")
        assert touching == sum(s(m) for m in range(n))
for n in range(1, 20001):
    total = sum(s(m) for m in range(n)) if n < 2 else total + s(n - 1)
    assert total >= n * math.log2(n) / 4 - 1e-9, n
    if n & (n - 1) == 0:
        assert 2 * total == n * round(math.log2(n))
print("Corollary 1.2: touching pairs among labels 0..n-1 = sum of digit sums (d <= 6); bound n log2 n / 4 for n <= 20000")
