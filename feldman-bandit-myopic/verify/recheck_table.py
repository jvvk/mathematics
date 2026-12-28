"""Independent recheck of the numbers printed in the paper. Shares no code with regret_check.py: it enumerates
every hidden arm and every win/loss sequence, and finds the regrets by trying all decision trees for three plays, with no Bellman
recursion on weights. The optimum for the table is computed in regret_check.py.
Exits nonzero if a printed value is wrong."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re, sys

def check(ok, *info):
    if not ok: sys.exit(f"FAILED {info}")

TEX = (Path(__file__).resolve().parent.parent / 'paper' / 'feldman.tex').read_text()
def row(label):  # numbers printed in the paper's table
    line = next((l for l in TEX.splitlines() if l.startswith(label + ' &')), '')
    cells = [c.strip().removesuffix(r'\\').strip() for c in line.split('&')[1:]]
    check(len(cells) == 4 and all(re.fullmatch(r'\$\d\.\d{3}\$', c) for c in cells), 'table row not found', label, cells)
    return [c.strip('$') for c in cells]
def printed_regret(x):
    m = re.search(r'\\tfrac(\d|\{\d+\})\{27\}\\ \\text\{ for \}x=%d' % x, TEX)
    check(m, 'regret not found in the paper', x); return F(int(m[1].strip('{}')), 27)
a, b = F(2, 3), F(1, 3)

def tail(prior, n, rule):
    out = [F(0)] * (n + 1)
    for h, p in enumerate(prior):
        for res in product((0, 1), repeat=n):
            pr, arms = F(p), []
            for t, r in enumerate(res):
                i = rule(arms, res[:t]); arms.append(i)
                q = a if i == h else b
                pr *= q if r else 1 - q
            for k in range(sum(res) + 1): out[k] += pr
    return out

def myopic(arms, res):  # a=2/3, b=1/3, uniform prior: likelihood of arm h is 2^(wins-losses of h) up to a constant
    net = [sum(1 if r else -1 for i, r in zip(arms, res) if i == h) for h in range(3)]
    return net.index(max(net))

def trees(m, n):  # all strategies as dicts from result prefixes to arms
    pre = [r for t in range(n) for r in product((0, 1), repeat=t)]
    for c in product(range(m), repeat=len(pre)): yield dict(zip(pre, c))

u = (F(1, 3),) * 3
T = {"myopic": (myopic, row("myopic strategy")), "same": (lambda x, r: 0, row("always the same arm")),
     "turn": (lambda x, r: len(r) % 3, row("arms 1, 2, 3, 1 in turn"))}
for name, (rule, want) in T.items():
    got = tail(u, 4, rule)[1:]
    check(all(abs(F(p) - x) < F(1, 2000) for p, x in zip(want, got, strict=True)), name, got, want)
    print(name, *want)
for x in range(4):
    want = printed_regret(x)
    best = [F(0)] * 3
    for t in trees(3, 3):
        v = tail((4, 2, x), 3, lambda arms, r: t[r])[2]
        best[t[()]] = max(best[t[()]], v)
    check(max(best) - best[1] == want, x, best, want); print("regret of arm 2 at 4 2", x, "=", want)
h = F(1, 2); p = F(2, 5)  # two-play example: sure arm 1/2, risky arm always or never wins
two = {"sure": h * max(h, p), "risky": p}; one = {"sure": h + (1 - h) * max(h, p), "risky": p + (1 - p) * h}
check(two == {"sure": F(1, 4), "risky": F(2, 5)} and one == {"sure": F(3, 4), "risky": F(7, 10)}, two, one)
text = " ".join(TEX.split())
for phrase in ("which gives them with probability $\\frac25$ instead of $\\frac14$", "which succeeds with probability $\\frac34$ instead of $\\frac7{10}$"):
    check(phrase in text, "two-play example not found in the paper", phrase)
print("two-play example ok")
