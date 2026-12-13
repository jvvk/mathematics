"""Check 26, part 2 (Claude, 2026-12-13): index 13, y18 = 1 + e, e != 0, v(e) >= 1/2. The top coefficients are
b18 = 1 - e^2, b17 = -1 + 3 e^2, so below valuation one the rows, E and the near-zero lift are those of
J' = J + {18} with the alternating top; every unit displacement has valuation >= 1/2 (divided equation at each unit
root), so displacements are ignored below weight 17 - r: s17gen in its bbar' = 0 mode for every row."""
import s17gen as G17

G17.FORCE_BP0 = True
G17.run_set("i13", (12, 13, 15, 16, 17, 18), labJ=(12, 13, 15, 16, 17))  # 5-adic labels: true J
