#!/usr/bin/env python3
"""Claude's check of Codex's corollary: the Andova-Skrekovski bound diam >= floor(sqrt(5n/3)) - 1 holds for G_{i,j}
iff j <= i+1 or 2j >= 11i-6, given the (proved) diameter formula. Exact integers: floor(sqrt(5n/3)) =
isqrt(floor(5n/3)) since floor(sqrt(floor(x))) = floor(sqrt(x)). COMPUTED range only, not a proof."""
import sys
from math import isqrt
from check_formula import formula
J = int(sys.argv[1])
bad = 0
for j in range(1, J + 1):
    for i in range(0, j + 1):
        n = 20 * (i * i + i * j + j * j)
        holds = formula(i, j) >= isqrt(5 * n // 3) - 1
        if holds != (j <= i + 1 or 2 * j >= 11 * i - 6):
            bad += 1
            print("disagree", i, j)
print(f"j <= {J}: {J*(J+3)//2} pairs, disagreements {bad}")
sys.exit(1 if bad else 0)
