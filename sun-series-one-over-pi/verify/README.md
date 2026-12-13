# Verification

Case numbers 1 to 4 in the scripts are the paper's series (2) to (5), in that order.

## Certificate (written with the proof)

| File | Checks | Paper |
|---|---|---|
| `certificate.py` | the identity for Q in Lemma 2.1 away from the boundary (the boundary cases are by hand), the curves through Sun's points (Table 1), identities (A) and (B) on each curve (Proposition 3.1) by exact elimination, the special values and the final exact reduction of alpha h + beta g at z0 (Section 6); output `certificate.out` | 2, 3, 6 |
| `modular.gp` | eta quotients E30, E10 and R30, R10; the Schwarzian identities to past their valence bounds (Lemma 4.2); the modular equations Phi of degrees 2, 7, 5 (level 30) and 5 (level 10) to past their polar bounds (Lemma 5.2); the diagonal factors, an exact count showing one real root of each diagonal in its range (Lemma 5.3), and Y''; output `modular.out` | 4, 5 |

## Separate recheck (shares no code with the certificate; not every check is exact)

| File | Checks | Paper |
|---|---|---|
| `recheck.py` | exact: P and Q annihilate G coefficientwise for j, l < 30, and each curve meets Sun's point; to finite order: (A) and (B) on power series of g and h computed from the double series to order z^30, with b rebuilt from the Schwarzian; sampled: the segment conditions of Section 3; numerical: the bounds B_M of Lemma 5.3, tau0 fixed by T, the transformation laws at two test points, R(tau0) = X(z0), (C) at z0, and alpha h + beta g against Sun's right sides to 25 digits; output `recheck.out` | 2-6 |
| `recheck_modular.gp` | own eta products; Schwarzian identities zero to q^248 (level 30) and q^252 (level 10), against valence bounds 144 and 44 (Lemma 4.2); each Phi, read from `modular.out` through `phis.gp`, zero to q^1244 and beyond; Y'' at the diagonal roots (exact in cases 3, 4, numerical in cases 1, 2); one real root of each diagonal in its range by exact real root isolation (Lemma 5.3; the same algorithm as the count in `modular.gp`, in separate code); output `recheck_modular.out` | 4, 5 |
| `phis.gp` | the polynomials Phi, copied from `modular.out` so that the recheck tests them | 5 |
| `run_gp.sh` | runs a GP file; fails unless the file is readable, GP exits 0, prints no error, and reaches the script's last line (`GP_SCRIPT_COMPLETE`) | |

## Mutation tests

`mutate.py` plants each wrong variant listed in a suite into a copy of the file and requires the run to fail with the diagnostic named in that mutant's `expect` field (the failed assertion or the GP error message); any other failure counts as inconclusive, not as a rejection.
`mutants_certificate.toml` (wrong constants and curve data in `certificate.py`), `mutants_modular.toml` (wrong
Schwarzian constants, wrong diagonal roots and wrong Y'' in `modular.gp`, run through `run_gp.sh`) and
`mutants_recheck.toml` (wrong right sides, weights, curve endpoints in `recheck.py`). Results: `mutation-results.txt`.

## Other files

- `fixed_x.py`, `fixed_x.out`: not used in the proof. The fixed-x equation of order four of Remark 2.3, by exact
  elimination (Codex's `fixed.py`, importing `certificate.py`); minimality is not proved.

- `exploration/`: the first checks, written before `recheck.py` and summarised in `VERIFY.md` (v1 PDEs and curves,
  v3 (A) and (B), v4 modular, v6 and v6b numerics, v8 bounds), with their outputs. These are working scripts that
  print their results rather than fail; nothing in the proof rests on them. `v6_numeric.out` is wrong for cases 1
  and 2 (it sums the double series (6) over a box of indices, which does not converge at those points); `v6b_cases12.py`
  sums by total degree, as Sun's series does, and replaces it. See `exploration/README.md`.
- `VERIFY.md`: the step-by-step verification table, as first recorded.
- `notes/codex-proof-report.md`: the proof as Codex first wrote it, from which the paper was drafted.
