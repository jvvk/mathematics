"""Independent test of Codex's colour-component involution on MY enumeration of coloured folded-walker histories.
History: sequence of events (colour, x, y); colour 0 = red (the S-tableau), 1 = blue. Each colour is a system of m
walkers at strictly increasing nonnegative integers starting/ending at (0..m-1); a step 0 -> -1 is a loop (x = y = 0).
Sign = (-1)^(number of red events) = (-1)^|S|. Target = C(2n,n) u_{2m}(n) (model.py) = closed 2m vicious walkers."""
import sys
from math import comb
from direct_involution import involution
from model import u
from walkers import closed_A

def my_histories(m, L):
    start = tuple(range(m)); out = []
    def steps(p):
        for i, x in enumerate(p):
            if x == 0: yield (0, 0, p)              # folding loop
            else:
                q = list(p); q[i] = x - 1
                if i == 0 or q[i-1] < q[i]: yield (x, x - 1, tuple(q))
            q = list(p); q[i] = x + 1
            if i == m - 1 or q[i] < q[i+1]: yield (x, x + 1, tuple(q))
    def rec(a, b, h):
        if len(h) == L:
            if a == start and b == start: out.append(tuple(h))
            return
        rem = L - len(h)
        if sum(x - y for x, y in zip(a, start)) + sum(x - y for x, y in zip(b, start)) > rem: return
        for x, y, q in steps(a): h.append((0, x, y)); rec(q, b, h); h.pop()
        for x, y, q in steps(b): h.append((1, x, y)); rec(a, q, h); h.pop()
    rec(start, start, []); return out

def sign(h): return (-1) ** sum(1 for c, _, _ in h if c == 0)

if __name__ == '__main__':
    for m, nmax in ((1, 5), (2, 5), (3, 4)):
        for n in range(1, nmax + 1):
            H = my_histories(m, 2*n); S = set(H)
            tot = sum(sign(h) for h in H)
            fixed = 0; fixed_neg = 0; bad = 0
            for h in H:
                g = involution(h, m)
                if g == h:
                    fixed += 1; fixed_neg += sign(h) < 0
                elif g not in S or involution(g, m) != h or sign(g) != -sign(h): bad += 1
            tgt = comb(2*n, n) * u(n, 2*m)
            print(f"k={2*m} n={n} objects={len(H)} signed={tot} fixed={fixed} fixed_neg={fixed_neg} bad={bad} "
                  f"target={tgt} closed2m={closed_A(2*m, 2*n)} {'PASS' if bad == 0 and fixed_neg == 0 and fixed == tgt == tot else 'FAIL'}",
                  flush=True)
            assert bad == 0 and fixed_neg == 0 and fixed == tgt == tot == closed_A(2*m, 2*n), (m, n)
