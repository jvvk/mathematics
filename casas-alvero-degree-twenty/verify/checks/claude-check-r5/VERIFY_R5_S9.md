# Claude's independent check of Codex round 5, ROUTE.md Sec 9 (2026-12-13)

Claim: in degree d = 8p^a (a >= 1) a nontrivial complex CA polynomial has every root of multiplicity M <= d/2, unless
p is in S = {3,5,7,11,17,23,43,47,149,257,2287,2417,33767,72053}.

## Step 1: transfer (Sec 4). Same mechanism as CLO Prop 15 / Theorem A (LEDGER L10, already verified by Claude):
the reduction is U(x^Q), U a degree-8 Hasse-CA polynomial over F_p-bar with roots 0 and 1, with multiplicity at 0
at least ceil(M/Q). M > 4Q gives multiplicity >= 5. p = 2: d is a prime power (known). VERIFIED (re-read).

## Step 2: degree-8 exclusion list. s9_check.py, own method (not Codex's resultants):
for m = 5, 6, 7, every assignment of witness roots to H_m..H_7 (55 assignments), I cap Z = (N) by Groebner basis over
the integers (Singular). N != 0 in all 55 (no characteristic-zero solution). Union of primes of the N: exactly S.
Each p in S has a geometric point (reduced ideal not the unit ideal), so S is exact for this test (as Codex says).
Result: s9_check.out. VERIFIED.

## Mutants (s9_check.py <name>)
- wrong-binom (binom(i,6) + 1): primes {3,5,7,11,37,47,317,2287,6217,35593}: detected.
- ordinary (f^(k) instead of H_k f): adds 2: detected.
- drop-sat (omit nonzero-root saturation): same list. Equivalent mutant, not a wrong variant: zero roots only raise
  the multiplicity at 0, cases already included. Recorded, not counted.
- allow0-at-m (zero root allowed at order m): same list; equivalent (a zero witness at order m only raises the multiplicity at 0). Recorded, not counted. Exit codes fixed 2026-12-13: mutant runs exit 1 when detected.
