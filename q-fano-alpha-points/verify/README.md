# Verification

Two sets of programs that share no code. `proof/` is the original computation (OpenAI's Codex); `recheck/` was
written afterwards by Anthropic's Claude to check it, reading from `proof/` only the exported list of 35,739 cases for
Theorem 1, which it re-derives and validates rather than trusts.

## proof/ (Codex)

`replay.sh` recompiles each program and compares its log with the shipped one byte for byte (CPU timings excepted).
Run from this folder: `sh proof/replay.sh main | symmetry | last`.

- `main`: `small.py`, `eight.py`, `fractional.py` (Proposition 9), `verify.cpp` (the 35,956 certificates of Theorem 1)
  and `mass.cpp` (the orbit count of Lemma 5).
- `symmetry`: `triples.cpp` (the 25 three-star sets), `stable.cpp` (the 1043 four-star sets and their involutions) and
  `involution.cpp` (the 870 four-star searches).
- `last`: `last.cpp` with `last.inc`, the 26,712 searches of the case r = s = 3, as three parallel parts.

## recheck/ (Claude)

- `enum.cpp` (about 6 minutes): the 55,552 Desarguesian stars; the 120,960 stars compatible with S0 (960 at each
  centre) and the 5,400 compatible with S0 and S1 (as a set identical to Codex's); |Stab(S0,S1)| = 192 by search; the
  1,728,108 edges and 129,341,980 anchored triangles; the 35,739 cases pairwise inequivalent by its own canonical form
  and complete by the orbit count. Writes `planes.txt` and `reps_planes.txt`. Output: `enum.out`.
- `lp_check.py`: Theorem 1. For each case, an integer y found by accelerated projected gradient on the least-squares
  problem of Lemma 7 (with a linear-program fallback), checked exactly against Lemma 6; branching on a line with fewest
  options where needed. All 35,739 excluded: 25 by the linear program, 3 needed branching (rep188-deep.json: case 188
  rerun with exhaustive branching only). `lp_check.py check` (about 3 minutes): self-tests with known answers, the
  structure of every residual instance, fresh re-decision of cases 0..19, every progress record a certificate.
- `fractional_check.py`: Proposition 9 in exact rational arithmetic from the operators alone.
- `thm2.cpp` (seconds): Theorem 2, stage A, from its own anchors. The 25 and 1043 star sets, complete by orbit count
  (sums 5,400 and 1,728,108); the 148 and 870 pairs with an involution fixing 16 vectors, 59 and 680 up to conjugation;
  per case the maps of Stab(X) commuting with g. Writes `thm2_cases.txt` (739 cases) and `thm2_cent.txt`. Output:
  `thm2.out2`.
- Stage B, two methods; `thm2_verdict.py` passes when every case is closed by at least one and neither finds a cover.
  - `thm2_check.py`: CP-SAT on the whole orbit exact-cover problem with Lemma 8; infeasible on 710 cases
    (`progress-thm2/`).
  - `thm2_split.py` with `dlx.cpp` (Knuth's dancing links): every cover of the fixed line orbits by fixed blocks with
    the required block inside W, reduced modulo the centraliser (each map rechecked, orbit sizes summed), then each
    residual of swapped-pair columns exhausted. Closed 709 cases: 343,118 residuals, no cover, 13,399,875,050 nodes
    (`progress-split/`). The 23 hardest cases give 26,712 representatives, Codex's count. `thm2_split.py crosscheck`
    re-decides random residuals with CP-SAT.
  - `run_thm2_all.sh` drives both (about 14 hours, one core, resumable; `run_thm2_all.out` is the log).
- `thm2_audit.py` (seconds): every real residual is infeasible, so a bug that hid a completion could not show in the
  run's result. The audit recomputes each step another way on four cases (choice counts by CP-SAT enumeration with
  Lemma 8 taken from the case data, representative counts by Burnside's lemma, residuals rebuilt with sets), reruns
  one case (same node count) and plants dlx results (a cover; an unfinished search) that the run must report open.
  `verdict_fixtures.sh` feeds `thm2_verdict.py` three doctored copies of the results (a missing case, an open
  residual, a reported cover) that it must reject.

## Mutation tests

`recheck/mutants/` holds the suites, the runner `mutate.py`, the logs of the last run and the summaries
(`*-mutants*.out`). Every control passes and every mutant is rejected:

| Suite | Target | Rejected |
|---|---|---|
| `enum.toml` | `enum.cpp` | 6 / 6 |
| `lp.toml` | `lp_check.py` | 8 / 8 |
| `thm2-dlx.toml` | `dlx.cpp` | 4 / 4 |
| `thm2-split.toml` | `thm2_split.py` (in place, restored after each run) | 8 / 8 |
| `thm2-verdict.toml` | `thm2_verdict.py` | 5 / 5 |

Run one from `recheck/`: `python3 mutants/mutate.py mutants/<suite>.toml` (the enum suite needs `enum` built
first: about 6 minutes per mutant). The suites ran in the author's work folder on 29-30 December 2026; their paths were
then made relative for this folder.
