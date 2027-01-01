# Independent checks (no shared code with r1-r5)

## certificates/ (built from the paper's text alone)
Standard library; each script exits nonzero on any failure. Coverage:
- `j4_A.py`: all 45 rectangle certificates (`r1/cuts.json`) and the 17 small covers (`r1/small.txt`).
- `j4_B.py`: the eligible pairs of A_5 and SL(2,5), both base polygons, the 2 x 252 switch records, the four words.
- `j4_C.py`: the six small words (`r3/small.txt`) and the group law behind them. It does NOT check the pairing lemma
  on parameter domains.
- `j4_D.py`: the arithmetic table (p = 3, 5, 7, 13 and all primes 11..997, every residue), the mixed-prime table,
  and formulas (2)-(4) on 324 face trees it builds itself (it does not reproduce Codex's 197 trees).
- `j4_E.py`: the A_5 identification, the face basis, det W, the transversal and the six block certificates. It reads
  its data tables from the paper source `parts/E.tex` (found at `paper/parts/E.tex` in the release folder).

## groups/ (evidence, not proofs)
Theorems tested on concrete groups; every Hamilton cycle is checked edge by edge. Needs OR-Tools and sympy.
- `claude-r1`: Cayley graphs of abelian-by-A_4 groups (CP-SAT); covers of K_4.
- `claude-r2`: A_5 and A_5 x H Cayley and coset graphs (CP-SAT, rotation search).
- `claude-r3`: class-two kernels from presentations (coset enumeration, CP-SAT on X); `gl23.py` tests GL(2,3)
  (order 48, normal Q_8 of index six) by backtracking on X.
- `claude-r4`: two groups of order 18,750 (class-three exponent-five kernel, both order-six quotients), coset graphs X.
- `claude-r5`: the graph lemma of Theorem E on formal covers with m = 14, 15 (`dump_graphs.py` with `lemma_posa.py`
  writes adjacency lists, `posa.cpp` searches them). These covers are far smaller than those the theorem needs.
