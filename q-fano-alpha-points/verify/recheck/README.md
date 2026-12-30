# Independent recheck of Theorems 1 and 2, 29-30 Dec 2026

Claude's own code; shares nothing with ../proof except the exported list of 5,402 stars and 35,739
representative tuples (export/verify_export.cpp, a dump-only copy of Codex's verify.cpp), and that list is
re-derived and validated here, not trusted.

- `enum.cpp` (c++ -O2 -std=c++17; ~6 min): Desarguesian spreads by GL6(2)-orbit of the F4-spread of F64 (55,552);
  stars compatible with S0 (120,960, 960 per center); with S0 and S1 (5,400, identical to Codex's set);
  |Stab(S0,S1)| = 192 by search (so one orbit of compatible ordered pairs); edges 1,728,108; anchored triangles
  129,341,980; the 35,739 representatives pairwise inequivalent (own canonical form over 20 x 192 maps) and
  sum 3840/|Stab(X)| = 129,341,980, so the list is complete. Output: enum.out.
- `lp_check.py` (~10 min): per representative, residual exact cover; integer y checked exactly against Lemma 6 of the paper
  (Lean: QFano.no_exactCover_of_certificate). y found by accelerated projected gradient on NNLS
  (y = Mz - 1 at the optimum is a certificate), LP fallback, then branching on a fewest-option line.
  Result (main run 29 Dec 2026): 35,739/35,739 excluded; 25 LP certificates (24 at the root, 1 below a split); 3 representatives needed
  branching (188, 951, 2599). Rep 188 hit the CP-SAT leaf at depth 3 in the main run; `lp_check.py deep 188` (30 Dec 2026) reruns it
  with branching only (rep188-deep.json): 46 splits, 14 certificates, 60 nodes with the root, no CP-SAT. Progress: progress/*.jsonl; `status` command.
- `lp_check.py check` (~3 min): self-test on instances with known answers (all lines and planes: no certificate;
  one plane: COVER; a 14-point system whose first branch is a decoy: COVER; two planes sharing a line: excluded),
  structure of all 35,739 residual instances, fresh re-decision of reps 0..19, and all progress rows `cert`.
- Mutation tests (mutants/): lp.toml 8/8 rejected (first run 29 Dec, final run 30 Dec after `deep` was added),
  enum.toml 6/6 rejected (29 Dec), controls pass; each
  mutant fails at its own assertion (logs in mutants/logs-*). Run: `python3 mutants/mutate.py mutants/<suite>.toml`.
- `fractional_check.py`: exact rational check of the eight-star fractional design (paper Prop. 9) from the
  operator table alone; reproduces 141 weight-one planes, 1,056 available planes, 1,344/336 lines of degree 4/6.
- Theorem 2 (an involution forces at most two alpha-points), PASSED 30 Dec 2026. Stage A, `thm2.cpp` (own anchors,
  no Codex data): 739 (set, involution) cases in thm2_cases.txt and, per case, the maps of Stab(X) commuting with g
  (thm2_cent.txt). Stage B, two methods, each case closed by at least one (`thm2_verdict.py`):
  - `thm2_check.py`: CP-SAT on the whole orbit exact cover with Lemma 8; infeasible on 710 cases.
  - `thm2_split.py`: every fixed-row cover with 1 - pres_inW blocks inside W (fixed lines lie in fixed blocks only),
    reduced modulo the centraliser (each map rechecked; orbit sizes must sum to the number of choices), then each
    residual of swapped-pair columns exhausted by dancing links (`dlx.cpp`, Knuth's Algorithm X). Closed 709 cases:
    343,118 residuals, no cover, 13,399,875,050 nodes. The 23 cases with r = s = 3 give 26,712
    representatives, the number of Codex's lists.
  - Both methods closed 680 cases. `thm2_split.py crosscheck`: 36 random residuals re-decided by CP-SAT, all
    infeasible (4 draws fell on cases with no fixed-row cover). Run driver: `run_thm2_all.sh` (~14 h single core).
  - `thm2_audit.py` (3 s): every real residual is infeasible, so it recomputes each step by another route on cases
    648, 722, 460, 14: choice counts by CP-SAT enumeration with Lemma 8 taken from the case data, representative counts
    by Burnside, residuals rebuilt with sets, a full rerun of case 722 (same nodes), and planted dlx results (a cover;
    an unfinished search) that run() must report as open. dlx selftest: STS counts 30/840/0, decoy, uncovered row.
  - Mutation tests (30 Dec 2026): thm2-dlx.toml 4/4, thm2-split.toml 8/8, thm2-verdict.toml 6/6 rejected (verdict
    against four doctored data folders, `verdict_fixtures.sh`), controls pass. Results in mutants/SUMMARY.txt.
