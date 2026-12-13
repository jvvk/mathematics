# MANIFEST: the 26 Checks of casas20.tex and the programs behind them

Compiled 2026-12-13 (about 17:10 GMT) from the files on disk, then revised in the two referee fix rounds of the same day: every row below describes the files as archived, and the section "Reproduction sequence" lists only runs that complete.

## Conventions

Folder abbreviations. Paths are relative to the folder that holds this manifest (`verify/` in the archive); the check folders sit in its subfolder `checks/`.

| short | folder |
|---|---|
| R1 | `checks/claude-check-r1/` (multiplicities 10 and 9; no VERIFY file: its record is the project's working notes, quoted below as LEDGER L8, L9 and STATUS.md) |
| P8 | `checks/claude-check-p8/` (multiplicity 8; record `VERIFY_PROOF8.md`, numbered by sections of round-3 PROOF8) |
| M7 | `checks/claude-check-m7/` (multiplicity 7; record `VERIFY_M7.md`, numbered as NOTE_CORE) |
| R5 | `checks/claude-check-r5/` (Theorem C; record `VERIFY_R5_S9.md`) |
| REF | `checks/claude-check-ref/` |
| PV | this folder (`verify/`) |
| CR4 | `checks/codex-route-r4/` (first implementation; driver `reproduce.py`, numbering `NOTE_CORE.md`) |
| CR3 | `checks/codex-route-r4/round3/` (the round-3 scripts the driver runs) |
| CR5 | `checks/codex-route-r5-general/` |

- "NC n" is Check n of `CR4/NOTE_CORE.md`. VERIFY_M7.md uses the same numbers.
- Records. Archived: `M7/VERIFY_M7.md`, `P8/VERIFY_PROOF8.md`, `R5/VERIFY_R5_S9.md`, `CR4/NOTE_CORE.md`, `CR5/ROUTE.md`. These are dated working logs kept as written. `VERIFY_M7.md`, `VERIFY_PROOF8.md` and `ROUTE.md` carry an errata header (fix round 4) listing the errors later found in them; `NOTE_CORE.md` opens with its own certificate correction; no error has been reported in `VERIFY_R5_S9.md`, which has no header. Where a record differs from this manifest or an archived transcript, those govern. Not archived: the project's working notes, cited as LEDGER (entries L8, L9) and STATUS.md; where a row relies on them it quotes the relevant text. The earlier first-implementation folder `codex-route-r2` is not archived; `CR3` holds the scripts the driver runs.
- Commands are run from the script's own folder. No run log records the exact invocations: the command lines below are reconstructed from each script's `sys.argv` / `os.environ` handling and from the output file names. Where the record states the arguments, the row says "(record)"; otherwise "(inferred)".
- Tools: `flint` = python-flint; `Singular` and `msolve` are called through `subprocess`. A helper's tools count for every script that imports it (`engine.py`, `p8engine.py`, `p9engine.py`, `lift7.py` import flint).
- Import chains inside M7: `lift7.py` -> `engine.py` (and reads `sieve7.json`, `dfs7_higher.json` at import); `lift3.py` -> `engine.py`, `lift7.py`; `s17gen.py` -> `lift3.py` (so also `lift7.py`, `engine.py`; reads `sieve7.json`). Inside P8: `s4c.py`, `s5.py` `exec` the head of `s4b.py`; `s5b.py`, `s5c.py`, `s5e.py` `exec` `s5.py`; `s5c.py` `exec`s parts of `s4c.py`; `s5d.py` `exec`s `s5c.py`; `s6d.py`, `s6e.py` `exec` `s6b.py`; `s7c/d/e/g.py` import `s7b.py`. Inside R1: `check_proof9_s4b/s5/s6/s6u10.py` `exec` `check_proof9_s1.py`.
- First implementation driver: `cd CR4 && python3 -B -u low.py reproduce.py` (from its docstring and NOTE_CORE line 7; needs Python, python-flint, Singular). Stages in `reproduce.py`: `old()` runs `round3/check10`, `check9`, `check8` (with `certfix` loaded as `cert12`), `check7`, logs `check10.log` to `check7.log`; `fresh()` runs `split`, `residual.verify17`, `unit.easy`, `lin.middle7`, logs `fresh.log`, `middle.log`; `finish()` runs `safeguards.boundary` + `final11.verify11` (`order11.log`), `safeguards.extra` + `exceptional.check12` (`exceptional.log`), `verify2.run` (`last2.log`), `verify13.run` (`last13.log`). Paper: "about seven minutes on a laptop". Stored transcript `CR4/reproduce.out`: 29 PASS lines, exit 0, regenerated 2026-12-13 with `python3 -B -u reproduce.py` (the same driver without the low-priority launcher).

---

## Check 1: chk:C (Theorem C, degree 8p^a, exceptional primes)

| item | content |
|---|---|
| record | `R5/VERIFY_R5_S9.md` ("Step 2: degree-8 exclusion list"); Codex `CR5/ROUTE.md` §9. Not in NOTE_CORE. |
| 2nd impl, scripts | `R5/s9_check.py` (no local imports); `PV/thmC_numbers.py` (every number displayed in the proof; sympy only) |
| commands | `python3 s9_check.py > s9_check.out` (inferred); `python3 thmC_numbers.py` (inferred) |
| outputs | `R5/s9_check.out` (55 assignments, union = 14 primes, "PASS", exit 0). `thmC_numbers.py`: transcript NOT FOUND (JOURNAL-READY-AUDIT J4 says PASS). |
| tools | s9_check: Singular (integer Groebner bases), sympy. thmC_numbers: sympy. |
| runtime | not recorded |
| 1st impl | `CR5/cubic.py` -> `cubic.out` ("matches all 14 rows"); command `python3 -B -u prior/low.py cubic.py > cubic.out` (`CR5/run.sh` line 16). Not part of `reproduce.py`. |
| mutants | `python3 s9_check.py <name> > mut_<name>.out` (record: "s9_check.py <name>"). `wrong-binom` -> `R5/mut_wrong-binom.out`: detected (primes {3,5,7,11,37,47,317,2287,6217,35593}). `ordinary` -> `R5/mut_ordinary.out`: detected (adds 2). `drop-sat` -> `R5/mut_drop-sat.out`: equivalent (same list). `allow0-at-m` -> `R5/mut_allow0-at-m.out`: equivalent (same list). Source: VERIFY_R5_S9.md "## Mutants". |

## Check 2: chk:sets (labels at 5, sets at 19, kept sets)

| item | content |
|---|---|
| record | NC 1. VERIFY_M7 row "Sieve m=7 (Check 1 row 7)"; VERIFY_PROOF8 row "1 sieve"; LEDGER L8 (m=10), L9 (m=9: "3159 5-adic labels, 50 integral sets at 19, same 14 compatible cases"). |
| 2nd impl, scripts | m=10: `R1/check.py` (labels at 5), `R1/check_proof10.py` (12 sets at 19, 7 compatible). m=9: `R1/check_proof9_s1.py`. m=8: `P8/s1.py`. m=7 (and m=8 control): `M7/sieve.py`. All four m: `REF/labels_all.py`. No local imports in any of them. |
| commands | `python3 check.py > check.out`; `python3 check_proof10.py > check_proof10.out`; `python3 check_proof9_s1.py > check_proof9_s1.out`; `python3 s1.py > s1.out` (writes `s1.json`); `python3 sieve.py 8; python3 sieve.py 7` appended to `sieve.out` (argv = m; writes `sieve<m>.json`, `sieve<m>.txt`); `python3 labels_all.py > labels_all.out` (all inferred) |
| outputs | `R1/check.out`, `R1/check_proof10.out`, `R1/check_proof9_s1.out`, `P8/s1.out`, `P8/s1.json`, `M7/sieve.out`, `M7/sieve7.json`, `M7/sieve7.txt`, `M7/sieve8.txt` (`sieve8.json` not present), `REF/labels_all.out` |
| tools | pure Python (math, itertools) |
| runtime | not recorded |
| 1st impl | CR3 `check10`, `check9`, `check8`, `check7`; driver stage `old()`; logs `CR4/check10.log` to `check7.log`. |
| mutants | see the section "Mutation suites" (check02_labels.toml, on `labels_all.py`); none for `sieve.py` |
| note | `REF/labels_all.out` (rerun 2026-12-13) prints, for each m, the label count, the labels used, the sets at 19, the kept sets and the kept sets under the restriction "s_m..s_9 not all zero" (61 and 147 for m = 8, 7), asserts the paper table, prints PASS and exits 0. The first implementation reproduces 3159, 15471, 47319 and every set count in the paper's table; only the totals 2268 and 5427 and the restricted counts 61 and 147 come from `labels_all.py` alone (stated in the paper, Section 10). |

## Check 3: chk:low (low ideals; D = 0 impossible for m = 8)

| item | content |
|---|---|
| record | NC 2. VERIFY_PROOF8 rows "3 scales" (by hand) and "3 unit ideals" (VERIFIED, `s3.py / s3.out`). |
| 2nd impl, scripts | `P8/s3.py` (the m=8 statement: D = 0 systems for r = 9, 10, 11, every pivot, p = 17 and 19). The same low-ideal construction is reimplemented for the other multiplicities and used inside later Checks: `R1/check_proof9_s2.py` (m=9, Check 5), `M7/low7.py` (p=19, Checks 14, 19), `M7/low17.py` (p=17, Checks 23 to 26). |
| commands | `python3 s3.py > s3.out` (inferred). `python3 low7.py <r>`, `python3 low17.py <r>` (argv = r). |
| outputs | `P8/s3.out`; `R1/check_proof9_s2.out`; `M7/low7_r10.out`, `M7/low7_r11.out`; `M7/low17_r10.out`, `M7/low17_r11.out` |
| tools | Singular, sympy |
| runtime | not recorded (Singular timeouts in code: 600 s s3, 300 s s2, 1500 s low7/low17) |
| 1st impl | `CR4/certfix.py` (loaded as `cert12` by `reproduce.py`), `CR3/arithmetic8.py` (`arithmetic8.scaled`); stage `old()`, `check8`, log `CR4/check8.log` ("Check 2, low homogeneous ideals for multiplicity 8") |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 4: chk:ten (multiplicity 10)

| item | content |
|---|---|
| record | NC 3. LEDGER L8 (VERIFIED 2026-12-12, "hand re-derivation + independent recomputation checks/claude-check-r1/check_proof10.py/.out"). No VERIFY file in R1. |
| 2nd impl, scripts | `R1/check_proof10.py` (no local imports); `R1/check.py` for the label rows at 5 |
| commands | `python3 check_proof10.py > check_proof10.out` (inferred) |
| outputs | `R1/check_proof10.out` (12 integral-E sets, the E(0) values, gcds of H, u = 8, second-order constant 10) |
| tools | pure Python |
| runtime | not recorded |
| 1st impl | CR3 `check10.py` (stage `old()`, `CR4/check10.log` must equal `CR3/check10.out`) |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 5: chk:nine (multiplicity 9)

| item | content |
|---|---|
| record | NC 4, 5, 6. LEDGER L9 (VERIFIED 2026-12-12: "s1 labels/sets, s2 Singular, s4 + s4b, s6 (u != 10), s6u10 (ramified), s5, Br"). STATUS.md 2026-12-12 PROOF9 entries. |
| 2nd impl, scripts | `R1/check_proof9_s1.py` (supports of P1, linear forms); `check_proof9_s2.py` (pivot 9, D = 0 impossible); `check_proof9_s4.py`, `check_proof9_s4b.py` (r = 9, 10); `check_proof9_s5.py` (case 22, r = 12); `check_proof9_s6.py` (r = 11, u != 10); `check_proof9_s6u10.py` (r = 11, u = 10, ramified). Helpers: `p9engine.py`, `p9lift.py`, `p9_validate.py` (holds `CASES`). Validation script `p9lift_validate.py`. |
| commands | `python3 check_proof9_<s>.py > check_proof9_<s>.out` for s in s1, s2, s4, s4b, s5, s6, s6u10 (inferred) |
| outputs | `R1/check_proof9_s1.out`, `_s2.out`, `_s4.out`, `_s4b.out`, `_s5.out`, `_s6.out`, `_s6u10.out`, `R1/check_proof9_Br.out` (B_r residues). Script that wrote `check_proof9_Br.out`: NOT FOUND. Output of `p9lift_validate.py`: NOT FOUND. |
| tools | s2: Singular, sympy. s4, s4b: flint (via p9engine). s5: sympy, flint. s6, s6u10: flint. |
| runtime | `check_proof9_s6.out`: 23 s for the degree-5 u-factor; `check_proof9_s6u10.out`: 92 s for case 6 |
| 1st impl | CR3 `check9.py` (stage `old()`, `CR4/check9.log`, PASS "Checks 4, 5, 6") |
| mutants | see the section "Mutation suites" (suite for this Check) |
| note | `check_proof9_s2.py` and `.out` were rewritten on 13 Dec at 16:59 and 17:03, after the L9 record. |

## Check 6: chk:eight-first (multiplicity 8, the 54 sets with r = 8, 9)

| item | content |
|---|---|
| record | NC 7. VERIFY_PROOF8 rows "1 scaled roots" (s1b.py), "1 elimination r = 8, 9" (s1b.py, 11 leaves = check8.out), "1 higher leaves" (s1c.py), "2 extra 5-adic restriction" (by hand). All VERIFIED. |
| 2nd impl, scripts | `P8/s1.py` (labels, writes `s1.json`), `P8/s1b.py` (reads `s1.json`; imports `p8engine.py`), `P8/s1c.py` (imports `p8engine.py`, `p8ser.py`, which imports `_ser_src.py`). |
| commands | `python3 s1.py > s1.out`; `python3 s1b.py > s1b.out`; `python3 s1c.py > s1c.out` (inferred) |
| outputs | `P8/s1.json`, `P8/s1.out`, `P8/s1b.out`, `P8/s1c.out` |
| tools | flint (p8engine, _ser_src) |
| runtime | not recorded |
| 1st impl | CR3 `check8.py` (`check8.test`), stage `old()`, `CR4/check8.log`; `CR3/series.py` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 7: chk:eight-19 (the eleven sets at 19)

| item | content |
|---|---|
| record | NC 8. VERIFY_PROOF8 rows "4 low residues" (s4a.py, s4c.py), "4 first-order search" (s4b.py/.out, s4c.py/.out), "4-5 lifts, r = 10" (s5.py, s5b.py), "4-5 lifts, r = 11 pivot 8" (s5c.py, s5d.py), "4-5 lifts, later pivot" (s5e.py). All VERIFIED. |
| 2nd impl, scripts | `P8/s4a.py`, `s4b.py`, `s4c.py`, `s5.py`, `s5b.py`, `s5c.py`, `s5d.py`, `s5e.py`. Helpers: `p8engine.py`, `lift.py` (imports p8engine), `s1.json`; the `exec` chain in Conventions. |
| commands | `python3 s4a.py > s4a.out` (writes `s4a_singular.out`); `python3 s4b.py > s4b.out`; `python3 s4c.py > s4c.out` (writes `s4c_leaves.pkl`); `python3 s5.py > s5.out`; likewise s5b to s5e (inferred) |
| outputs | `P8/s4a.out`, `s4a_singular.out`, `s4b.out`, `s4c.out`, `s4c_leaves.pkl`, `s5.out`, `s5b.out`, `s5c.out`, `s5d.out`, `s5e.out`; partial `s4c_run1.out` (see last section) |
| tools | s4a: Singular, sympy. s4b: flint, sympy. s4c: Singular (minAssGTZ), flint, sympy. s5 to s5e: flint, sympy. |
| runtime | degree-107 orbit in GF(19^856): 288 to 331 s per index (`s4c_run1.out`) |
| 1st impl | CR3 `cert19.py` (imported by `check8.py`), `series.py`; stage `old()`, `CR4/check8.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |
| note | `s4b.out` was rerun from the current `s4b.py` on 13 Dec (identical except one timing line); `s4c.out` was regenerated from the current `s4c.py` (see the superseded table). |

## Check 8: chk:small17 (small centroid at 17)

| item | content |
|---|---|
| record | NC 9. VERIFY_PROOF8 rows "6 prime 17 setup", "6 small centroid" (VERIFIED, `s6a.py / s6a.out`) |
| 2nd impl, scripts | `P8/s6a.py` (reads `s1.json`) |
| commands | `python3 s6a.py > s6a.out` (inferred) |
| outputs | `P8/s6a.out` |
| tools | flint, sympy |
| runtime | not recorded |
| 1st impl | CR3 `cert17.py` (`cert17.small_centroid`), stage `old()`, `CR4/check8.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 9: chk:unit17 (unit centroid at 17)

| item | content |
|---|---|
| record | NC 10. VERIFY_PROOF8 rows "6 unit centroid rows" (s6a.py), "6 two-cluster, r = 8, 9" (s6b.py / s6b.out; s6b_w.py). VERIFIED. |
| 2nd impl, scripts | `P8/s6a.py`, `P8/s6b.py`, `P8/s6b_w.py` (each reads `s1.json`) |
| commands | `python3 s6b.py > s6b.out`; `python3 s6b_w.py` (inferred) |
| outputs | `P8/s6a.out`, `P8/s6b.out`. `s6b_w.py`: transcript NOT FOUND. |
| tools | flint (s6a also sympy) |
| runtime | not recorded |
| 1st impl | CR3 `cert17.py` (`cert17.seventeen`, `cert17.outer`), `CR4/check8.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 10: chk:deep17 (row I = {12,13,14,16} at 17, delta >= 1/2)

| item | content |
|---|---|
| record | NC 12 (the prose before it is NC 11). VERIFY_PROOF8 rows "6 row I = {12,13,14,16}, d = t" (s6c.py, s6d.py), "6 row, d > t" (s6c.py), "6 row, d >= 1/2" (s6e.py / s6e.out). VERIFIED. |
| 2nd impl, scripts | `P8/s6e.py` for the Check itself; `P8/s6c.py`, `P8/s6d.py` for the preceding prose. s6d and s6e `exec` `s6b.py`. |
| commands | `python3 s6c.py > s6c.out`; `python3 s6d.py > s6d.out`; `python3 s6e.py > s6e.out` (inferred) |
| outputs | `P8/s6c.out`, `P8/s6d.out`, `P8/s6e.out` (regenerated 2026-12-13: one complete run) |
| tools | s6c: Singular, sympy. s6d: sympy (flint via s6b). s6e: sympy, flint. |
| runtime | not recorded |
| 1st impl | CR3 `cert17.py` (`cert17.inner`, `cert17.deep17`), `CR4/certfix.py` (`certfix.diagonals`), `CR4/check8.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 11: chk:twelve (index 12 at 19, delta = t)

| item | content |
|---|---|
| record | NC 13. VERIFY_PROOF8 rows "§7 d=t, pivots 11/10/9 (Singular std, s7b.out)", "§7 d=t, pivot 8 (msolve F4 s7c.py -> p8.msout; enumeration s7d.py -> s7d.out)", "§7 d=t, the ten tuples (s7g.py, s7h.py -> s7h.out)". VERIFIED. |
| 2nd impl, scripts | `P8/s7a.py` (forms of E; reads `s1.json`, imports `p8engine.py`), `P8/s7b.py` (pivots 11, 10, 9), `P8/s7c.py` (writes msolve input `p8.ms`), `P8/s7d.py` (F19 enumeration), `P8/s7g.py` (root multiplicities), `P8/s7h.py` (lifts of the nine tuples). s7c, s7d, s7g import `s7b.py`. |
| commands | `python3 s7a.py > s7a.out`; `python3 s7b.py > s7b.out`; `python3 s7c.py` (writes `p8.ms`); `msolve -P 1 -f p8.ms -o p8.msout` (flags confirmed 2026-12-13: a rerun gives a byte-identical `p8.msout`); `python3 s7d.py > s7d.out` (enumerates the F19 points by brute force and factors the degree-10 eliminating polynomial, whose coefficients are copied into the script from `p8.msout`; it asserts ten simple F19 roots); `python3 s7g.py`; `python3 s7h.py > s7h.out` (inferred) |
| outputs | `P8/s7a.out`, `P8/s7b.out` (pivots 11, 10, 9; rerun 2026-12-13, PASS, exit 0), `P8/p8.ms`, `P8/p8.msout`, `P8/s7d.out` (the ten F19 points), `P8/s7h.out`. `s7g.py`: transcript NOT FOUND. |
| tools | s7b: Singular, sympy. s7c: sympy + msolve. s7d: sympy. s7g: flint, sympy. s7h: sympy. |
| runtime | Singular std on pivot 8 timed out at 1500 s; "msolve finished in minutes" (VERIFY_PROOF8) |
| 1st impl | `CR4/certfix.py` (`certfix.twelve`, loaded as `cert12`), `CR3/series.py`; `CR4/check8.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |
| note | `s7b.out` was regenerated on 13 Dec from the current `s7b.py`, which runs pivots 11, 10, 9 and routes pivot 8 to `s7c.py`, msolve and `s7d.py`. |

## Check 12: chk:deep19 (index 12 at 19, delta > 1/6)

| item | content |
|---|---|
| record | NC 14. VERIFY_PROOF8 rows "§7 d>t, D=0 at pivot 8 (s7e.py -> s7e.out)", "§7 d>t deep table (s7f.py -> s7f.out)". VERIFIED. |
| 2nd impl, scripts | `P8/s7e.py` (imports `s7b.py`), `P8/s7f.py` (no local imports) |
| commands | `python3 s7e.py > s7e.out`; `python3 s7f.py > s7f.out` (inferred) |
| outputs | `P8/s7e.out`, `P8/s7f.out` |
| tools | s7e: sympy, flint. s7f: sympy. |
| runtime | not recorded |
| 1st impl | `CR4/certfix.py` (`certfix.deep19`); `CR4/check8.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 13: chk:seven-first (131 sets with r = min J in {7,8,9})

| item | content |
|---|---|
| record | NC 15. VERIFY_M7 rows "Check 15a" (dfs7.py), "Check 15b" (lift7.py, control7.py, lift3.py, sing7.py, control3.py). The four extra sets at 17 in the prose after this Check are rows "Check 15c" (s17m7.py, s17m7b.py). VERIFIED. |
| 2nd impl, scripts | `M7/dfs7.py` (imports `engine.py`; reads `sieve7.json`), `M7/lift7.py` (imports `engine.py`; reads `sieve7.json`, `dfs7_higher.json`), `M7/lift3.py` (helper), `M7/sing7.py` (imports `lift3.py`, `lift7.py`; reads `lift7_progress.jsonl`), `M7/control7.py`, `M7/control3.py`. Prose after the Check: `M7/s17m7.py`, `M7/s17m7b.py` (Check 15c; see Check 15 for the supersession). |
| commands | `python3 dfs7.py > dfs7.out` (writes `dfs7_higher.json`); `python3 lift7.py [leaf list]` (argv: comma list or `status`; progress `lift7_progress.jsonl`); `python3 sing7.py [leaf list]`; `python3 control7.py`; `python3 control3.py`; `python3 s17m7.py > s17m7.out`; `python3 s17m7b.py > s17m7b.out` (inferred) |
| outputs | `M7/dfs7.out` ("higher leaves: 1443"), `M7/dfs7_higher.json`, `M7/lift7.out`, `M7/lift7_progress.jsonl` (1443 lines), `M7/sing7.out`, `M7/sing7_progress.jsonl` (16 lines), `M7/s17m7.out`, `M7/s17m7b.out`. `control7.py`, `control3.py`: transcripts NOT FOUND. |
| tools | flint (engine). sing7/lift3: flint via engine. s17m7: flint. s17m7b: flint, sympy. |
| runtime | not recorded in the record; per-leaf seconds printed in `sing7.out` |
| 1st impl | CR3 `check7.py`, `CR3/p17m7.py`; stage `old()`, `CR4/check7.log` (PASS "Check 15, multiplicity 7, 226 -> 153 -> 18") |
| mutants | `control3.py`: "3 planted mutants all fail it"; `control7.py`: "wrong residues fail" (VERIFY_M7 row "Check 15b"). The original output files were not kept; the suite check13_seven_first.toml reruns both (log `checks/mutants/check13_seven_first.log`). |

## Check 14: chk:seven-ten (eight sets with r = 10)

| item | content |
|---|---|
| record | NC 16. VERIFY_M7 rows "Check 16 (r = 10, 8 sets): pivot structure", "Check 16: components 0-15", "Check 16: components 16, 17". VERIFIED. |
| 2nd impl, scripts | `M7/low7.py` (pivots, d > t), `M7/comp16.py` (imports `low7.py`; Singular minAssGTZ), `M7/check16.py` (imports `engine.py`, `lift7.py`, `low7.py`; reads `sieve7.json`, `comp16.out`), `M7/sing16.py` (imports `engine.py`, `lift3.py`, `lift7.py`, `check16.py`; reads `check16_progress.jsonl`) |
| commands | `python3 low7.py 10 > low7_r10.out` (record: "low7.py r = 10"); `python3 low7.py 9` (record: "low7.py 9"); `python3 comp16.py` (writes `comp16.out` itself); `python3 check16.py <0..15> > check16_small.out`, `python3 check16.py 16,17 > check16_big.out` (record gives "16,17"; argv = comma list of components); `python3 sing16.py` (inferred) |
| outputs | `M7/low7_r10.out`, `M7/comp16.out`, `M7/check16_small.out`, `M7/check16_big.out`, `M7/check16_progress.jsonl` (144 lines), `M7/sing16_progress.jsonl` (8 lines). Transcript of `low7.py 9`: NOT FOUND. `sing16.py` .out transcript: NOT FOUND (progress file only). |
| tools | low7, comp16: Singular, sympy. check16: flint, sympy. sing16: flint. |
| runtime | `check16_big.out`: per-set elapsed times up to 711 s (fields 19^430 and 19^1176) |
| 1st impl | `CR4/lin.py` (`lin.middle7`), `CR4/big.py`, `CR4/lift7.py`; stage `fresh()`, `CR4/middle.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 15: chk:seven-unit17 (indices 11 and 14 at 17)

| item | content |
|---|---|
| record | NC 17. VERIFY_M7 row "Check 17 (indices 11, 14 at 17)": `s17gen.py` (supersedes `s17m7.py`), `s17gen_c17.out`; the bbar' = 0 row by `s17bp0.py`. VERIFIED. |
| 2nd impl, scripts | `M7/s17gen.py` (imports `lift3.py`, hence `lift7.py`, `engine.py`; reads `sieve7.json`); `M7/s17bp0.py` (runs `s17m7.py` through `runpy` with `sys.argv = ["s17m7.py", "{}"]` to obtain `Epoly`, so `s17m7.py` is still a dependency) |
| commands | `python3 s17gen.py '{"i11": [11,14,16,17,18], "i14": [13,14,15,17,18]}' > s17gen_c17.out` (argv is a JSON map name -> J; names from the output, J from the paper; inferred); `python3 s17bp0.py` (inferred) |
| outputs | `M7/s17gen_c17.out` (regenerated 2026-12-13 from the current `s17gen.py`; it now treats the bbar' = 0 row of i11 as one half leaf with all near-zero witnesses 0, the case of `s17bp0.py`; the earlier transcript, which printed NOT HANDLED HERE for that row, is `s17gen_c17_v1.out`), `M7/s17bp0.out` (first saved 2026-12-13: "root equation at 12: 5 -> IMPOSSIBLE", exit 0). |
| tools | s17gen: flint, sympy. s17bp0: flint, sympy. |
| runtime | not recorded |
| 1st impl | `CR4/unit.py` (`unit.easy` for indices 11, 14), `CR4/deep.py`; stage `fresh()`, `CR4/fresh.log` |
| mutants | `checks/mutants/check15_unit17.toml`: goldcheck of `s17gen.py` on the Check 15 sets (`s17gen_c17.out`) and on the Check 23 sets (`s17gen_c23.out`); 2/2 rejected. |

## Check 16: chk:split (index 5, a label at 9, 15 or 18 nonzero)

| item | content |
|---|---|
| record | NC 18 (case I). VERIFY_M7 row "Check 18 (index 5 ...)", Case I. VERIFIED. |
| 2nd impl, scripts | `M7/s18.py` (no local imports; writes `s18res.sing` and runs it) |
| commands | `python3 s18.py > s18.out` (inferred) |
| outputs | `M7/s18.out`, `M7/s18res.sing` |
| tools | Singular, sympy |
| runtime | not recorded |
| 1st impl | `CR4/split.py` (`split(Js[5])`), stage `fresh()`, `CR4/fresh.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 17: chk:res (index 5, one smaller root, resultants)

| item | content |
|---|---|
| record | NC 18 (case II). VERIFY_M7 row "Check 18", Case II and "The 16 equal-bit assignments". VERIFIED. |
| 2nd impl, scripts | `M7/s18.py` (same run as Check 16) |
| commands | as Check 16 |
| outputs | `M7/s18.out` (16 cases "deg gcd(r1, r2) in u = 0"), `M7/s18res.sing` |
| tools | Singular, sympy |
| runtime | not recorded |
| 1st impl | `CR4/res.py` (imported by `split.py`), stage `fresh()`, `CR4/fresh.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 18: chk:i17 (index 17, two small roots)

| item | content |
|---|---|
| record | NC 19. VERIFY_M7 row "Check 19 (index 17 ...)": s19a.py, s19.py (Parts A, B1a, B1b), s19b2.py, s19lift.py (B2), s19b3.py (B3). VERIFIED. |
| 2nd impl, scripts | `M7/s19a.py` (reads `sieve7.json`), `M7/s19.py` (imports `engine.py`, `lift3.py`, `lift7.py`; writes `s19small.sing`), `M7/s19b2.py`, `M7/s19b3.py`, `M7/s19lift.py` (imports `engine.py`, `lift3.py`) |
| commands | `python3 s19a.py`; `python3 s19.py`; `python3 s19b2.py > s19b2.out`; `python3 s19b3.py > s19b3.out`; `python3 s19lift.py > s19lift.out` (inferred) |
| outputs | `M7/s19small.sing`, `M7/s19b2.out`, `M7/s19b2.sing`, `M7/s19b3.out`, `M7/s19b3.sing`, `M7/s19lift.out`. Transcripts of `s19a.py` and `s19.py` (Parts A, B1a with "1,837 solves"): NOT FOUND. |
| tools | s19: Singular, sympy, flint (engine). s19a: sympy. s19b2, s19b3: Singular. s19lift: flint. |
| runtime | not recorded |
| 1st impl | `CR4/residual.py` (`verify17`), `CR4/finish17.py` (`finish17.small`, `finish17.higher`), `CR4/t17.py`, `CR4/outer17.py`; stage `fresh()`, `CR4/fresh.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 19: chk:part (indices 3, 4, 10: the 98 entries)

| item | content |
|---|---|
| record | NC 20 (first part). VERIFY_M7 row "Check 20 step 1 (... entries)" (compparts.py 19 11, c20gen.py, c20gen_fac.py, c20dbl.py) and row "Check 21 (D = 0 branch ...)" for the one D = 0 entry (c21a.py). VERIFIED (entry list). |
| 2nd impl, scripts | `M7/compparts.py` (imports `low7.py`, `low17.py`), `M7/compparts_lib.py` (`divdiff`; imports `low7.py`), `M7/c20gen.py` (imports `compparts_lib.py`, `low7.py`), `M7/c20gen_fac.py` (imports `low7.py`), `M7/c20dbl.py` (imports `low7.py`; reads `compparts_19_11.jsonl`, `c20gen.out`), `M7/c21a.py` (imports `low7.py`) |
| commands | `SKIP_GENERIC=1 python3 compparts.py 19 11 > compparts_19_11.out` (checkpoints to `compparts_19_11.jsonl`; the generic pattern (v1, v2, v3) is skipped, as it times out in Singular; the run of record without the flag is `compparts_19_11_interrupted.out`); `python3 c20gen.py` (runs `msolve -v 1 -t 4 -P 1 -f c20gen.ms -o c20gen.out`); `python3 c20gen_fac.py > c20gen_fac.out` (writes `compparts_19_11_all.json`: 2885 points, 120 orbits; the full-ideal msolve cross-check `msolve -v 2 -t 4 -P 1 -f c20full.ms -o c20full.out` runs only with `FULL=1` and exceeded its 3000 s cap); `python3 c20dbl.py`; `python3 c21a.py` (inferred) |
| outputs | `M7/compparts_19_11.out` (`SKIP_GENERIC=1` run: 36 patterns from the checkpoint, the generic one skipped, exit 0; the interrupted run of record is `compparts_19_11_interrupted.out`), `M7/compparts_19_11.jsonl`, `M7/c20gen.ms`, `M7/c20gen.out` (1339 points), `M7/compparts_19_11_all.json`, `M7/c20full.ms`, `M7/c20full.out` (empty). Transcripts of `c20dbl.py` and `c21a.py`: NOT FOUND. |
| tools | compparts: Singular, sympy. c20gen: msolve, sympy. c20gen_fac: msolve, flint, sympy. c20dbl: flint, sympy. c21a: Singular, sympy. |
| runtime | generic pattern: Singular timed out at 3000 s, msolve 2 s (VERIFY_M7); full-ideal msolve cross-check (`c20gen_fac.py` with `FULL=1`) hit its 3000 s cap and never completed |
| 1st impl | `CR4/rur.py`, `CR4/orbits.py`, `CR4/standard.py`, `CR4/test11.py`, `CR4/certpivot.py`; stage `finish()`, `final11.verify11`, `CR4/order11.log` |
| mutants | see the section "Mutation suites" (suite for this Check) |

## Check 20: chk:chain (the 97 entries with D != 0)

| item | content |
|---|---|
| record | NC 20. VERIFY_M7 row "Check 20 tests (97 D != 0 entries)". VERIFIED. |
| 2nd impl, scripts | `M7/c20chain.py` (imports `engine.py`, `low7.py`; reads `compparts_19_11.jsonl`, `c20gen.out`), `M7/c20lift.py` (imports `engine.py`, `lift7.py`, `c20chain.py`; reads `c20chain.jsonl`), `M7/c20sing.py` (imports `engine.py`, `lift3.py`, `lift7.py`, `c20chain.py`, `c20lift.py`), `M7/c20dd.py` (imports `engine.py`, `lift7.py`, `c20chain.py`, `c20lift.py`), plus `M7/c20dbl.py` (Check 19) |
| commands | `python3 c20chain.py` (appends `c20chain.jsonl`); `python3 c20lift.py` (progress `c20lift_progress.jsonl`; `python3 c20lift.py status` prints status); `python3 c20sing.py`; `python3 c20dd.py [entry list] > c20dd.out` (argv = comma list of entries; runs `main()` then `summary()`); summary rerun `python3 c20dd.py > c20dd_summary.out` (every unit is in the progress file, so it only re-reads it); full rerun of fix round 3 in `c20dd_run3.out` |
| outputs | `M7/c20chain.jsonl` (96 lines), `M7/c20lift_progress.jsonl` (84), `M7/c20sing_progress.jsonl` (11), `M7/c20dd.out` (ends "exit 134"), `M7/c20dd_progress.jsonl` (84 records, fix round 3, each with the field `notroot`), `M7/c20dd_run3.out` (the full rerun), `M7/c20dd_summary.out` ("entries 28, units 84/84, unknown entries [], incomplete records [], missing [], survivors 0, notroot 0, singular branches 33", the signatures of both singular sets equal to the expected ones, exit 0). Earlier files, kept for the record: `M7/c20dd_progress_v1.jsonl` (its records lack `notroot`, so the current summary rejects them), `M7/c20dd_summary_v1.out` |
| tools | flint (all), sympy (c20chain) |
| runtime | not recorded |
| 1st impl | `CR4/tri.py`, `CR4/third.py`, `CR4/orbits.py`, `CR4/test11.py`; stage `finish()`, `CR4/order11.log` |
| mutants | Fresh progress files (fix round 3; the earlier ones are in `mut/v1/`). `MUT=noE python3 c20dd.py 45 > mut/c20dd_noE.out`: rejected, 218 survivors on entry 45, exit 1. `MUT=G2 python3 c20dd.py 7,18,45 > mut/c20dd_G2.out`: rejected, 6178 singular branches where none are expected, exit 1. `python3 c20dd.py 999 > mut/c20dd_unknown999.out`: rejected as an unknown entry, exit 1. The summary checks every requested entry exists, every record has exactly the expected fields, and the singular branches by count and by signature (sha256 of the sorted branches) against {(12, 3), (12, 10)}. |
| note | `c20dd.out` is the original interrupted run (ends "exit 134"), made before the summary was tightened; `c20dd_run3.out` is the full rerun of fix round 3 (its summary line predates the duplicate-records field added in round 4); `c20dd_summary.out` was regenerated with the current script in round 4 (same values, plus "duplicate records []"). |

## Check 21: chk:homog (the D = 0 entry; homogeneous branch)

| item | content |
|---|---|
| record | NC 21. VERIFY_M7 row "Check 21 (D = 0 branch at 19, r = 11)": c21a.py to c21f.py. VERIFIED. Its objection to the first implementation's series expansion was wrong (errata header; `c21g.py`). |
| 2nd impl, scripts | `M7/c21a.py` (imports `low7.py`), `M7/c21b.py`, `M7/c21c.py` (imports `engine.py`, `lift7.py`), `M7/c21d.py` (imports `s17proj.py`), `M7/c21e.py` (imports `engine.py`), `M7/c21f.py` (imports `s17proj.py`), `M7/c21g.py` (pure Python: the root near -1 of the outer polynomial as a series in alpha, r0 over F19) |
| commands | `python3 c21a.py`; `python3 c21b.py`; `python3 c21c.py > c21c.out`; `python3 c21d.py > c21d.out` (superseded, does not complete; not part of the reproduction sequence); `python3 c21e.py`; `timeout 3600 python3 c21f.py > c21f.out` (argv: optional case names; with none it also runs the drop-one mutants and checkpoints each case and mutant to `c21f_progress.jsonl`; a run starts afresh, moving an existing progress file aside, unless `RESUME=1`, and a resumed run rejects any malformed or duplicate record, or one whose equation or chart count differs from that fixed by the case definitions (fix round 5); the five drop-one mutants are fixed by the definition of `y14 = new`, not read from the checkpoint; each msolve basis element must match the grammar [+-]term([+-]term)* with no whitespace (fix round 5) and is parsed term by term with like terms combined modulo 1009, and a malformed or constant element is a crash, not an answer); `python3 c21g.py > c21g.out`. |
| outputs | `M7/c21c.out`, `M7/c21d.out` (four cases; see last section), `M7/c21f.out` (five cases, all charts empty; five drop-one mutants, all detected; exit 0), `M7/c21f_progress.jsonl` (10 records), `M7/c21g.out` (root = -1 + 2 alpha + 5 r0 + o(r0): the alpha^2 and alpha^3 coefficients vanish modulo 19, PASS, exit 0). Transcripts of `c21a.py`, `c21b.py`, `c21e.py`: NOT FOUND. |
| tools | c21a: Singular, sympy. c21b: sympy. c21c: flint, sympy. c21d: Singular, sympy. c21e: flint. c21f: msolve, sympy. c21g: none. |
| runtime | c21d `y14 = new` ran over 23 min (VERIFY_M7) |
| 1st impl | `CR4/casesdeep.py`, `CR4/d3.py`, `CR4/safeguards.py` (`safeguards.boundary`); stage `finish()`, `CR4/order11.log` |
| mutants | `c21f.py` drops each equation of the `y14 = new` system: all five drop-one mutants detected (`c21f.out`, exit 0). `c21d.py` drop-one mutants for `y14 = 0`: not run; `c21d.py` itself is superseded by `c21f.py`. `MUT=c3 python3 c21g.py > mut/c21g_c3.out` (coefficient of alpha z^3 changed) and `MUT=c1 ... > mut/c21g_c1.out` (coefficient of alpha^3 z changed, which makes the alpha^3 term nonzero): both FAIL, exit 1. |

## Check 22: chk:pivot9 (the later pivot 9)

| item | content |
|---|---|
| record | NC 22. VERIFY_M7 row "Check 22 (later pivot 9 at 19)". VERIFIED. |
| 2nd impl, scripts | `M7/c22a.py` (imports `engine.py`), `M7/c22b.py` (imports `low7.py`), `M7/c22c.py` (imports `engine.py`) |
| commands | `python3 c22a.py > c22a.out`; `python3 c22b.py > c22b.out`; `python3 c22c.py > c22c.out` (argv: optional parts, default `B6 D E`; inferred) |
| outputs | `M7/c22a.out`, `M7/c22b.out`, `M7/c22c.out` (exit 0) |
| tools | c22a: flint (engine). c22b: Singular, flint, sympy. c22c: sympy, flint (engine). |
| runtime | not recorded |
| 1st impl | `CR4/certpivot.py`, `CR4/high9.py`, `CR4/innerlast.py`, `CR4/last3.py`, `CR4/test11.py`; stage `finish()`, `CR4/order11.log` |
| mutants | `MUT=A12 python3 c22c.py` -> `M7/mut/c22c_A12.out`: detected (AssertionError "E nonzero below X^4"). `MUT=E0` -> `M7/mut/c22c_E0.out`: detected (same assertion). `MUT=J3` -> `M7/mut/c22c_J3.out`: detected (AssertionError "Codex residues not a solution"). Source: VERIFY_M7 row "Check 22", "Mutants (mut/c22c_*.out): A12 ..., E0 ..., J3 ... each fail an assertion". |

## Check 23: chk:i2 (indices 2 and 12 at 17, rows below r = 12)

| item | content |
|---|---|
| record | NC 23. VERIFY_M7 row "Check 23 (indices 2, 12 at 17, rows r = 7, 8, 9)". VERIFIED. |
| 2nd impl, scripts | `M7/s17gen.py` (dependencies as Check 15), `M7/s23dbl.py` (imports `lift3.py`, `s17gen.py`), `M7/s17proj.py` (no local imports), `M7/s23bp0.py` (imports `s17gen.py`) |
| commands | `python3 s17gen.py '{"i2": [14,17,18], "i12": [12,13,14,17,18]}' > s17gen_c23.out` (inferred); `python3 s23dbl.py > s23dbl.out`; `python3 s17proj.py "$(cat s17proj_i2_cases.json)" > s17proj_i2.out` (argv: JSON cases, optional index of the equation to drop; case names `i2_half`, `i2_bp0a`, `i2_bp0b`; the JSON was recovered on 2026-12-13 from the session transcript of the original run and saved as `M7/s17proj_i2_cases.json`); `python3 s23bp0.py` (inferred) |
| outputs | `M7/s17gen_c23.out`, `M7/s23dbl.out` (54 branches, "branches not dead: 0"), `M7/s17proj_i2.out` (4 + 63 + 127 patterns finite). `s23bp0.py`: transcript NOT FOUND. |
| tools | s17gen: flint, sympy. s23dbl: flint via imports. s17proj: Singular, sympy. |
| runtime | not recorded |
| 1st impl | `CR4/verify2.py` (`verify2.run`), `CR4/lift2.py`, `CR4/all2.py`, `CR4/u12.py`, `CR4/projective.py`, `CR4/proj4.py`; stage `finish()`, `CR4/last2.log` |
| mutants | `python3 s23dbl.py <any argument>` (plain root equation for the second root): "goes singular in all 34 two-root branches" (detected). `s17proj.py` with a dropped equation: "dropping one equation makes every pattern infinite" (detected). Source: VERIFY_M7 row "Check 23". The original output files were not kept; both were regenerated on 2026-12-13: `mut/s23dbl_mut.out` and `mut/s17proj_i2_proj_drop0.out` (194/194 patterns infinite, exit 1). |
| note | `s23dbl.out` was regenerated on 13 Dec from the current `s23dbl.py` ("branches not dead: 0", exit 0). |

## Check 24: chk:common (common row I = {12,13,14,16}, indices 2 and 12)

| item | content |
|---|---|
| record | NC 24 and NC 25. VERIFY_M7 rows "Check 24 (r = 12 at 17), later pivots and constants", "Check 24 pivot 7, D = 0", "Check 24 pivot 7, D != 0 and P'(x11) = 0", "Check 24 inner endpoints and pivot 10", "Check 24 pivot 7, d < 1 with repeated x11", "Check 25 (D = 0, d >= 1/2): matrix and E test", "Check 25 special cases", "Check 25 mutants (mut/)". VERIFIED. |
| 2nd impl, scripts | `M7/s24a.py` (imports `s17gen.py`), `M7/s24b.py`, `M7/s24c.py`, `M7/s24e.py`, `M7/s24f.py` (each imports `low17.py`), `M7/s24d.py` (msolve decoder), `M7/ee17c.py` (imports `low17.py`), `M7/ee17c_E.py` (imports `s17gen.py`), `M7/check25c.py` (imports `low17.py`), `M7/check25c_orbit.py` (imports `check25c.py`, `low17.py`), `M7/proj25.py` (imports `s17proj.py`), `M7/ex2c.py`, `M7/row3c.py` (imports `low17.py`, `s17gen.py`), `M7/row2c.py` |
| commands | `python3 s24a.py`; `python3 s24b.py endpoints` and `python3 s24b.py 8,9,10,11 > s24b_later.out` (usage comment in `s24b.py`); `python3 s24c.py` (runs `msolve -v 1 -f s24c_<case>.ms -o s24c_<case>.out` for cases D0 and dP); `python3 s24d.py s24c_<case>.out s24c_<case>.ms` (argv: msolve output, msolve input); `python3 s24e.py > s24e.out`; `python3 s24f.py > s24f.out`; `python3 ee17c.py > ee17c.out`; `python3 ee17c_E.py > ee17c_E.out`; `python3 check25c.py > check25c.out`; `python3 check25c_orbit.py > check25c_orbit.out`; `python3 proj25.py > proj25.out`; `python3 ex2c.py > ex2c.out`; `python3 row3c.py > row3c.out`; `python3 row2c.py solve > row2c.out`, `python3 row2c.py inner15 > row2c_inner.out`, `python3 row2c.py > row2c_scan.out` (argv modes: `solve`, `inner15`, none; all three rerun 2026-12-13 from the current script: the first two reproduce the stored files exactly, the third, a valuation scan over u, was saved then) (inferred unless stated) |
| outputs | `M7/s24b_endpoints.out` (rerun 2026-12-13, exit 0), `M7/s24b_later.out`, `M7/s24c_D0.ms`, `M7/s24c_D0.out`, `M7/s24c_dP.ms`, `M7/s24c_dP.out`, `M7/s24c.log`, `M7/s24c_dP.log`, `M7/ee17c.out`, `M7/ee17c_E.out`, `M7/check25c.out`, `M7/check25c_orbit.out`, `M7/proj25.out`, `M7/ex2c.out`, `M7/row3c.out`, `M7/row2c.out`, `M7/row2c_inner.out`, `M7/row2c_scan.out`. `M7/s24e.out` (pivot 9 with a9 = 0 added: unit ideal; pivot 10 points; exit 0), `M7/s24f.out` (the constants of the record; exit 0), both run 2026-12-13. `s24b_later.out` alone leaves pivot 9 with D != 0, P'(x11) = 0 at vdim 26; `s24e.py` closes it. NOT FOUND: transcripts of `s24a.py`, `s24d.py`. |
| tools | s24b, s24c: msolve (and Singular via `low17.py`), sympy. s24d: flint, sympy. s24f: flint, sympy. ee17c, ee17c_E, check25c, check25c_orbit, ex2c, row3c: sympy. proj25: Singular, sympy. row2c: pure Python. |
| runtime | msolve on the D != 0, P'(x11) = 0 system: 474 s (VERIFY_M7; `s24c_dP.log`: 474.17 s elapsed); `s24c.log` D0: 0.05 s; Singular in `s24b.out` timed out at 1500 s |
| 1st impl | `CR4/exceptional.py` (`exceptional.pivot17`, `exceptional.classify`, `exceptional.check12`), `CR4/ee17.py`, `CR4/ex2.py`, `CR4/lower17.py`, `CR4/depth17.py`, `CR4/q30.py`, `CR4/quad17.py`, `CR4/safeguards.py` (`safeguards.extra`), `CR4/proj4.py`; stages `finish()`, logs `CR4/exceptional.log`, `CR4/last2.log` |
| mutants | `cd mut && python3 -B check25c_r13.py > check25c_r13.out` (b13/b12 = 11; `mut/low17.py` is an unchanged copy of `low17.py` for the import): detected, both index-12 passes of the control (lines 4 and 20 of `check25c.out`) are lost and a spurious index-2 pass appears at line 2 (compare with `check25c.out`). `cd mut && python3 -B row2c_b16.py solve > row2c_b16_solve.out` (b16 = 1): detected, the forced w moves from 10 (control `row2c.out`) to 3; `mut/row2c_b16.out` is the same mutant in the default scan mode, which does not show w. `proj25.py` drop-one-equation mutants (built in): `M7/proj25.out`, 8 of 8 "infinite: detected". |
| note | `s24b.py 8,9,10,11`, `row2c.py solve` and `row2c.py inner15` were rerun on 13 Dec from the current scripts and reproduce `s24b_later.out`, `row2c.out` and `row2c_inner.out`; `proj25.out` was regenerated from the current `proj25.py`. |

## Check 25: chk:i13a (index 13, y18 small and y18 = 1 + e)

| item | content |
|---|---|
| record | NC 26. VERIFY_M7 row "Check 26 (index 13 at 17, J = {12,13,15,16,17})". VERIFIED. |
| 2nd impl, scripts | `M7/s26.py` (writes `s26_patterns.json`), `M7/s17proj.py`, `M7/s26b.py` (imports `s17gen.py`) |
| commands | `python3 s26.py > s26.out` (writes `s26_patterns.json`); `python3 s17proj.py "$(cat s26_patterns.json)" > s26_proj.out`; `python3 s26b.py > s26b.out`; `python3 s17proj.py "$(cat s26b_cases.json)" > s26b_proj.out` (JSON recovered from the session transcript and saved as `M7/s26b_cases.json`) |
| outputs | `M7/s26_patterns.json`, `M7/s26_proj.out` (18 patterns finite), `M7/s26b.out`, `M7/s26b_proj.out` (32 patterns finite), `M7/s26.out` (regenerated 13 Dec: 18 assignments, 0 STOP, exit 0). |
| tools | s26: flint. s17proj: Singular, sympy. s26b: flint, sympy via s17gen. |
| runtime | not recorded |
| 1st impl | `CR4/verify13.py` (`verify13.run`), `CR4/j13top.py`, `CR4/projective.py`; stage `finish()`, `CR4/last13.log` |
| mutants | `s17proj.py` with a dropped equation: "mutant (drop an equation) infinite" for s26_proj and "mutant infinite" for s26b_proj (record). Regenerated 2026-12-13: `mut/s26_proj_drop0.out` (18/18 infinite) and `mut/s26b_proj_drop0.out` (32/32 infinite, exit 1). |

## Check 26: chk:i13b (index 13, rows r = 10, 11)

| item | content |
|---|---|
| record | NC 27. VERIFY_M7 row "Check 27 r = 11 (index 13 at 17, pivot 7, D != 0)". The r = 10 part and the r = 11 later pivots have no row in VERIFY_M7; they are recorded in STATUS.md, 2026-12-13 (evening): "r = 10 done (... s27b.py, projective). r = 11: later pivots 8, 10 excluded by the quadratic form (s27c.py) ...". |
| 2nd impl, scripts | `M7/low17.py`; `M7/r10pts.py` (imports `low17.py`); `M7/s27a.py` (imports `low17.py`, `s17gen.py`; r = 10 only now); `M7/s27b.py` (imports `low17.py`, `s17gen.py`); `M7/s17proj.py`; `M7/s27c.py`, `M7/s27d.py` (import `low17.py`, `s17gen.py`); `M7/s27e.py` (imports `s17gen.py`) |
| commands | `python3 low17.py 10 > low17_r10.out`; `python3 low17.py 11 > low17_r11.out`; `python3 r10pts.py` (writes `r10pts.out`); `python3 s27a.py 10 > s27a_r10.out` (argv = r); `python3 s27b.py`; `python3 s17proj.py "$(cat s27_r10dt_cases.json)" > s27_proj_r10dt.out` and `python3 s17proj.py "$(cat s27_r10dgt_cases.json)" > s27_proj_r10dgt.out` (JSON recovered from the session transcript and saved; `Y` is the root of the nonzero small witnesses (slots 7, 8, 9, 11, 14 when d = t, slot 7 alone when d > t), `Z1`, `Z2` the noncentroid unit witnesses at slots 10 and 18); `python3 s27c.py > s27c.out` (rerun 2026-12-13 after a fix: a_j is now evaluated at each point; pivot 9 gives a_9 = 4 and 13); `python3 s27d.py > s27d.out`; `python3 s27e.py > s27e.out` (inferred) |
| outputs | `M7/low17_r10.out`, `M7/low17_r11.out`, `M7/r10pts.out`, `M7/s27a_r10.out`, `M7/s27_proj_r10dt.out`, `M7/s27_proj_r10dgt.out`, `M7/s27c.out`, `M7/s27d.out`, `M7/s27e.out` ("ALL CASES EXCLUDED: True", exit 0). `s27b.py`: transcript NOT FOUND. |
| tools | low17, r10pts, s27a, s27d: Singular, sympy. s27c: Singular, flint, sympy. s27e: sympy. s17proj: Singular, sympy. |
| runtime | `s27a.py 11` abandoned after more than 30 min and 5.4 GB (VERIFY_M7) |
| 1st impl | `CR4/verify13.py` (`verify13.low`), `CR4/dd13.py`, `CR4/ram13.py`, `CR4/projective.py`; stage `finish()`, `CR4/last13.log` |
| mutants | `MUT=noE python3 s27e.py` -> `M7/mut/s27e_noE.out`: detected ("ALL CASES EXCLUDED: False"). `MUT=R` -> `M7/mut/s27e_R.out`: numbers change (R = 6, q = 8X^2), final line still "ALL CASES EXCLUDED: True". `MUT=F2` -> `M7/mut/s27e_F2.out`: numbers change (E/q = 12X^2), final line still "ALL CASES EXCLUDED: True". Source: VERIFY_M7 row "Check 27 r = 11": "Control mutant (E/q dropped) leaves every case consistent; mutants R+1 and F2 + qZ9^2 change the numbers." |

---

## Superseded or partial transcripts

| file | state | replaced or completed by |
|---|---|---|
| `P8/s7b.out` | regenerated 2026-12-13 from the current `s7b.py`: pivots 11, 10, 9, PASS, exit 0; pivot 8 is not attempted (it timed out in Singular) | pivot 8: `P8/s7c.py` -> `p8.ms` -> `msolve -P 1 -f p8.ms -o p8.msout`; `P8/s7d.py` -> `s7d.out` |
| `P8/s4c_run1.out` | all 24 components done, the degree-107 orbit last (no leaves, 288 to 331 s); crashes at the later pivot with `AssertionError: H(0)=0 not simple` | `P8/s4c.out` (regenerated 2026-12-13 from the current `s4c.py`: all 24 components including the degree-107 orbit, which has no higher leaves, then the later pivot and the leaf summary; exit 0) |
| `P8/s6e.out` | regenerated 2026-12-13: one complete run (the old file held a traceback followed by the rerun) | resolved |
| `M7/s24b.out` | inner-endpoint lines complete, then `TimeoutExpired` (Singular, 1500 s) | `M7/s24b_later.out` (later pivots); `M7/s24c.py` -> `s24c_D0.out`, `s24c_dP.out`, decoded by `s24d.py` (pivot 7); `M7/s24b_endpoints.out` (rerun 2026-12-13, exit 0) |
| `M7/s24b_main.out` | empty (0 lines) | as for `s24b.out` |
| `M7/compparts_19_11_interrupted.out` | 36 of 37 patterns, then `TimeoutExpired` (3000 s) on the generic pattern, "exit 1" (renamed from `compparts_19_11.out`; the new `compparts_19_11.out` is the `SKIP_GENERIC=1` run, exit 0) | `M7/c20gen.py` -> `c20gen.out` (msolve); merged by `c20gen_fac.py` -> `compparts_19_11_all.json` |
| `M7/comp20.py` | no output file; full minAssGTZ "killed after 95 min" (STATUS.md) | `M7/comp20c.py`, then `M7/compparts.py 19 11` |
| `M7/comp20b.out`, `M7/comp20b.log` | Singular error "`fa` is not defined"; the log is empty | `M7/compparts.py 19 11` |
| `M7/comp20c.out` | 26 patterns only; per STATUS.md the run "lost all 26 finished patterns when the 27th died" | `M7/compparts.py 19 11` with checkpoint `compparts_19_11.jsonl` |
| `M7/c20full.out` | empty; msolve total-count cross-check hit its cap (record: "not run") | none (cross-check not done; `c20gen_fac.py` runs it only with `FULL=1`) |
| `M7/c20dd.out` | ends "exit 134" after entry 87; all 84 units present in the progress file | `M7/c20dd_summary.out` (from the full rerun `c20dd_run3.out` of fix round 3: 84/84 units, 0 survivors, 0 non-roots, exactly the expected 33 singular branches with matching signatures, exit 0) |
| `M7/c21d.out` | four cases only; `y14 = new` ran over 23 min and has no line; no mutant lines | `M7/c21f.py` -> `c21f.out` (msolve charts; all cases and the five drop-one mutants, exit 0) |
| `M7/s27a_r11.out` | single line "exit 143"; run abandoned (more than 30 min, 5.4 GB) | `M7/s27d.py` -> `s27d.out`, `M7/s27e.py` -> `s27e.out` |
| `M7/s27a_r10_lp.out` (12:08), `M7/s27a_r10_prev.out` (12:22) | earlier runs of `s27a.py 10`; same rows in a different order | `M7/s27a_r10.out` (12:35) |
| `M7/s17m7.py`, `M7/s17m7.out` | superseded for Check 17 (record: wrong r = 8 polynomial, missing s^e factor, sign rule at bbar' = 0; results unchanged). Still cited for Check 15c and still executed by `s17bp0.py`. | `M7/s17gen.py` |
| `M7/s17_c17.out`, `M7/s17_c23.out` | outputs in the `s17m7.py` format (header "Lucas at 17 ... == (1) small centroid") on the Check 17 and Check 23 sets | `M7/s17gen_c17.out`, `M7/s17gen_c23.out` |
| `M7/s17exact.py`, `M7/s17exact_i2.out`, `M7/s17exact_i2_half.sing` | characteristic-0 exact-pattern test on `i2_half` only; not cited in VERIFY_M7 | `M7/s17proj.py` -> `s17proj_i2.out` (the record's route for these patterns) |
| `CR4/reproduce.out` | regenerated 2026-12-13 by `python3 -B -u reproduce.py`: all PASS lines carry the current `passed(...)` labels, exit 0 | resolved |
| `M7/s17gen_c17_v1.out` | Check 15 run of an earlier `s17gen.py` (bbar' = 0 row printed as NOT HANDLED HERE) | `M7/s17gen_c17.out` (2026-12-13) |
| `M7/s18res.sing` | the archived copy had been overwritten by an in-place mutant run (binomial binom(21-k, i-k)); `s18.out` was the control's | regenerated 2026-12-13 from the control `s18.py` (`s18.out` identical); mutant runs can no longer overwrite it: goldcheck gives every run its own temporary `CHECK_SIDE_DIR`, where `s18.py` writes its side files |
| `M7/s27c.out` | printed a_9 = 13 at both pivot-9 points (a_9 evaluated at the last point only) | regenerated 2026-12-13 after the fix: a_9 = 4 and 13 |

Scripts edited after their stored output, and how each was settled (2026-12-13, second fix round). Rerun in a scratch copy of the check folders and compared with the archived transcript: `M7/s17m7.py`, `M7/s24b.py 8,9,10,11`, `M7/row2c.py solve` and `inner15`, `M7/sieve.py 8` then `7` (also `sieve7.json`, `sieve7.txt`, `sieve8.txt`), `P8/s4b.py`: identical, except one timing line in `s4b.out` ("r=10 done 2 s" against "1 s"). Regenerated from the current script: `P8/s4c.py`, `P8/s7b.py`, `M7/c20dd.py` (summary), `M7/s23dbl.py`, `M7/proj25.py`, `M7/s27c.py`, `M7/c21f.py`, `M7/s26.py`, `M7/s17proj.py` (all its stored outputs reproduce: `s26_proj.out`, `s26b_proj.out`, `s17proj_i2.out`, `s27_proj_r10dt.out`, `s27_proj_r10dgt.out`). Not rerun: `M7/comp20b.py`, whose stored output is a Singular error and which is superseded by `compparts.py` (see the table above).


## Reproduction sequence

Tools: Python 3 with python-flint and sympy, Singular, msolve. Each step runs from the folder named, with the commands
of the Check's "commands" row; steps 2 to 4 follow the Checks in order, because later folders read files that earlier
steps write.

1. First implementation: `cd checks/codex-route-r4 && python3 -B -u low.py reproduce.py` (about seven minutes on a
   laptop; 29 PASS lines, exit 0; `-B` is needed, the driver asserts that no bytecode is written).
2. Theorem C and Checks 2 to 5: R5, REF, R1, then `P8/s1.py`, `P8/s3.py`.
3. Multiplicity 8 (Checks 6 to 12): P8, in the order of the rows. Pivot 8 of Check 11 is `s7c.py`, then
   `msolve -P 1 -f p8.ms -o p8.msout`, then `s7d.py`.
4. Multiplicity 7 (Checks 13 to 26): M7. Run `sieve.py 8` and `sieve.py 7` first (they write `sieve7.json`), then
   `dfs7.py` (writes `dfs7_higher.json`), because `lift7.py` reads both at import and most later scripts import it.
   `lift7.py`, `check16.py`, `compparts.py`, `c20lift.py` and `c20dd.py` checkpoint to their progress files and resume.
5. Mutation suites: `cd checks/mutants && sh run_all.sh` (a fresh run: an existing `progress.txt` is first moved to
   `prev_logs/`, and the run stops with FAILED, running nothing, if that move fails; `RESUME=1 sh run_all.sh` resumes
   an interrupted run, and only then are suites recorded with exit=0 skipped; exits 0 only if every suite exits 0). Do not edit or run anything in the check
   folders while it runs: in-place suites mutate the scripts themselves.

Runs that do not complete, and are not part of the sequence: `M7/comp20.py`, `M7/comp20b.py`, `M7/comp20c.py`
(superseded by `compparts.py`); `compparts.py 19 11` without `SKIP_GENERIC=1` (the generic pattern times out; it is
`c20gen.py`); `c20gen_fac.py` with `FULL=1` (the msolve total-count cross-check, never completed); `s24b.py` before its
2026-12-13 edit (its old main mode timed out, `s24b.out`; the current default runs the inner endpoints only, like
`s24b.py endpoints`); `M7/c21d.py` (superseded by `c21f.py`; its case `y14 = new` does not finish); `s27a.py 11`
(abandoned; Check 26 uses `s27d.py`, `s27e.py`); `P8/s7b.py` at pivot 8 (use `s7c.py` and msolve).

## Mutation suites (added 2026-12-13, referee fix round)

Runner: `checks/mutants/mutate.py` (archived copy). From `checks/mutants/`: `python3 -I mutate.py <suite>.toml` for one
suite, or `sh run_all.sh` for all of them (a fresh run, or resumed with `RESUME=1`, as above; `progress.txt` holds one
line per finished suite and a final ALL-DONE or FAILED line; the records of earlier runs are in `prev_logs/`). Each
suite runs its control first, then each mutant; it exits 0 only if the control passes and every mutant is rejected.
Since fix round 4 every suite runs `checks/mutants/goldcheck.py <script> <golden.out> [args]` (or `<script> -` when the
script checks its own outcome) and names `fail_pattern = '^GOLDCHECK-REJECTED: '` and `fail_exit = 1`. goldcheck has
three statuses: 0 PASS; 1 REJECTED (changed outcome against the recorded transcript, a failed assertion, or a line of
the script's own output starting with FAIL), printed as a line starting `GOLDCHECK-REJECTED: `; 3 CRASH (any other
exception, a signal, a solver failure or a timeout). The runner counts a rejection only for exit status exactly 1
together with a line matching that anchored pattern (`fail_exit`, added to the runner in fix round 4), and goldcheck
scrubs the marker from any script output it echoes, so a crash is INCONCLUSIVE and a crashing control stops the suite.
Each goldcheck run gets a fresh temporary directory in `CHECK_SIDE_DIR`; `s18.py` and `c20gen.py` write their side
files (`s18res.sing`, `c20gen.ms`, `c20gen.out`) there, so a mutant run cannot overwrite the archived copies. The runner
restores each mutated source file after its mutant (and on SIGTERM); it does not restore output files, which is why
side files are isolated instead. Scripts that call Singular (`s3.py`, `s6c.py`, `low7.py`, `s18.py`) reject a run whose output
is not of the expected form, since Singular reports errors on standard output with exit 0; from fix round 5,
`s3.py`, `s6c.py` and `low7.py` parse every printed basis polynomial against a strict grammar in the ring's own
variables and require consistent records (vdim 0 exactly for the unit ideal). Fresh full run in fix round 4 (`checks/mutants/progress.txt`; the first pass is also in `prev_logs/progress_round4_first.txt`): 18 of 19 suites exit 0 and 35 of 36 mutants rejected, every one with exit 1 and the anchored marker. The 36th, `D z^11` in Check 19, was INCONCLUSIVE (exit 3, a crash; its output was not kept). It did not reproduce: it was rejected with exit 1 in seven runs on a scratch copy (one direct, three under goldcheck, three under the runner) and in a rerun of the Check 19 suite alone, after which all 19 suites exit 0 and 36 of 36 mutants are rejected, none by a crash. That run is archived as `prev_logs/progress_round4.txt` and the round-3 run as `prev_logs/progress_round3.txt`. After the round-5 changes to `s3.py`, `s6c.py`, `low7.py`, `c20gen.py` and `c21f.py`, a fresh full run (`progress.txt`) gave 19 of 19 suites exit 0 and 36 of 36 mutants rejected on the first pass, every one with exit 1 and the anchored marker, none INCONCLUSIVE.

| Paper Check | suite | script(s) under test | mutants rejected | recorded as not counted |
|---|---|---|---|---|
| 2 | check02_labels.toml | claude-check-ref/labels_all.py (asserts the Check 2 table) | 3/3 | s15 = 0 dropped; b10 = -1 dropped (both implied by the other conditions, checked directly) |
| 3 | check03_low.toml | claude-check-p8/s3.py (asserts every D = 0 low ideal is the unit ideal) | 2/2 | A_i + 1, pivot 0, a9 equation dropped (emptiness unchanged; not informative) |
| 4 | check04_ten.toml | claude-check-r1/check_proof10.py (asserts the Check 4 table and constants) | 3/3 | |
| 5 | check05_nine_s1/s4/s6.toml | check_proof9_s1.py, _s4.py, _s6.py (outcome asserts added) | 2/2, 1/1, 1/1 | |
| 6 | check06_eight_first.toml | claude-check-p8/s1b.py via goldcheck; p8engine.py mutated in place | 2/2 | |
| 7 | check07_eight19.toml | s4b.py, s5.py via goldcheck | 2/2 | |
| 8 | check08_small17.toml | s6a.py via goldcheck | 2/2 | sign of binom(3, i-17) in the multipliers (floor division by 17 hides it) |
| 9 | check09_unit17.toml | s6b.py via goldcheck | 1/1 | |
| 10 | check10_deep17.toml | s6c.py, s6e.py via goldcheck | 2/2 | A_i + 1 in s6e (crash: CoercionFailed, inconclusive) |
| 11 | check11_twelve.toml | s7d.py (asserts ten F19 points), s7h.py via goldcheck | 2/2 | |
| 12 | check12_deep19.toml | s7f.py, s7e.py via goldcheck | 1/1 | |
| 13 | check13_seven_first.toml | claude-check-m7/control7.py (re-lifts every seventh leaf, a sample), control3.py; lift7.py mutated | 2/2 | |
| 14 | check14_seven_ten.toml | low7.py 10 via goldcheck | 2/2 | |
| 15 and 23 | check15_unit17.toml | s17gen.py via goldcheck, first on the Check 15 sets (golden `s17gen_c17.out`), then on the Check 23 sets (golden `s17gen_c23.out`) | 2/2 | |
| 16-17 | check16_17_index5.toml | s18.py via goldcheck | 2/2 | |
| 18 | check18_index17.toml | s19lift.py via goldcheck | 2/2 | |
| 19 | check19_part.toml | c20gen.py via goldcheck (1339 points and the whole parametrization = c20gen_golden.out; msolve failure or a malformed parametrization, including a zero separating form or a denominator sharing a factor with the eliminating polynomial (fix round 5), is a CRASH, exit 3) | 2/2 | see the suite's header: count-only test was too weak |
| 20 | (existing) | c20dd.py MUT=noE, MUT=G2, unknown entry 999; planted progress files MUT=dup (a duplicated record), badJ (a wrong J), badidx (an unknown index) | mut/c20dd_noE.out, mut/c20dd_G2.out, mut/c20dd_unknown999.out, mut/c20dd_dup.out, mut/c20dd_badJ.out, mut/c20dd_badidx.out (all exit 1); MUT=junk (an extra record with key ["junk", 3], fix round 5): exit 1; MUT=outscope (a broken record of entry 0) and MUT=key0 (a record with key [0], fix round 5) with entries 45: exit 0, as a subset run must (mut/c20dd_junk.out, mut/c20dd_key0.out) | |
| 21 | (existing) | c21f.py drop-one-equation mutants (5/5, msolve exit codes checked); c21g.py MUT=c3, c1 | c21f.out; mut/c21g_c3.out, mut/c21g_c1.out (exit 1) | |
| 22 | (existing) | c22c.py MUT=A12, E0, J3 | mut/c22c_*.out | |
| 23 | (existing) | s23dbl.py mut | mut/s23dbl_mut.out (34 singular branches) | |
| 23 | (added 2026-12-13) | `python3 s17proj.py "$(cat s17proj_i2_cases.json)" 0` | mut/s17proj_i2_proj_drop0.out (194/194 patterns infinite, FAIL, exit 1) | |
| 24 | (existing) | mut/check25c_r13.py, mut/row2c_b16.py solve, proj25.py drop-one | mut/check25c_r13.out, mut/row2c_b16_solve.out, proj25.out | |
| 25 | (existing) | `python3 s17proj.py "$(cat s26_patterns.json)" 0` | mut/s26_proj_drop0.out (18/18 infinite) | |
| 25 | (added 2026-12-13) | `python3 s17proj.py "$(cat s26b_cases.json)" 0` | mut/s26b_proj_drop0.out (32/32 infinite, exit 1) | |
| 26 | (added 2026-12-13) | `python3 s17proj.py "$(cat s27_r10dt_cases.json)" 0`, same for `s27_r10dgt_cases.json` | mut/s27_r10dt_proj_drop0.out, mut/s27_r10dgt_proj_drop0.out (2/2 infinite each, exit 1) | |
| 26 | (existing) | s27e.py MUT variants | mut/s27e_*.out | |
| 1 | (existing) | claude-check-r5/s9_check.py wrong-binom, ordinary (exit 1 = detected) | mut_*.out | drop-sat, allow0-at-m (equivalent) |

Golden transcripts regenerated in this round (old copies replaced, reason): s6e.out (old file held a traceback followed
by the complete rerun; the new file is that rerun alone), s7d.out (s7d.py crashed in sympy's modular factor_list with
python-flint ground types; now factors with FLINT and asserts the ten points), s5d.out (one added header line printed by
the s4c.py code it executes; rest identical). Reruns for clean transcripts: c21f.out, proj25.out, s27e.out,
check_proof9_s*.out, check_proof10.out, s9_check.out, c20dd_summary.out, s4c.out (now including the degree-107 orbit),
s7b.out (pivots 11, 10, 9; pivot 8 is s7c/s7d), s24b_endpoints.out, codex-route-r4/reproduce.out.
Note: mut/low17.py was overwritten by a copy of low17.py during this round, so that mut/check25c_r13.py imports the unmutated helper. Its earlier content was not backed up; the mutant itself (b13/b12 = 11) is in check25c_r13.py, not in low17.py.
