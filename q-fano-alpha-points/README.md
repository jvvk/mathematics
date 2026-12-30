# At most four α-points in a binary q-analogue of the Fano plane

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Bar chart of upper bounds on the number of alpha-points of a binary q-Fano plane: Kurz 42 (November 2026), Badalov 21 (2 December 2026), Braun 22 (13 December 2026), Kim 15 (27 December 2026, a Lean reduction to two computer-checked statements), this note 4."></p>

<p align="center"><b>A binary q-analogue of the Fano plane has at most four α-points, and at most two if it has a nontrivial automorphism.</b><br><sub>Earlier bounds: 42, 21, 22, and 15 by a Lean reduction to two computer-checked statements; the existence of the design is open.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A binary q-analogue of the Fano plane, or q-Steiner system S<sub>2</sub>(2,3,7), is a set of 3-dimensional subspaces of
𝔽<sub>2</sub><sup>7</sup> containing every 2-dimensional subspace exactly once. Whether one exists is open; Kiermaier calls it
arguably the most important open problem in the theory of q-analogues of designs. A point is an α-point if the line
spread the design induces at it is Desarguesian. Kurz bounded the number of α-points by 42, Badalov by 21 and,
independently, Braun by 22. Kim proved in Lean that two statements about hyperplane sections imply 15; the first is
Badalov's theorem and the second an exhaustive computer search, and neither is formalised. A public sketch (Codex and
Zakharov, isitsolved iis:2611.00173, 28 November 2026) derives 39 from Kurz's Lemma 6.11; its review asks for one
missing case. The bounds here are computer-assisted too.

- **Theorem 1.** A binary q-analogue of the Fano plane has at most four α-points.
- **Theorem 2.** If it has a nontrivial automorphism, it has at most two α-points (the searches exclude completions
  invariant under the automorphism). With the theorem of Kiermaier, Kurz
  and Wassermann that the automorphism group has order at most two, a design with three or four α-points has trivial
  automorphism group.

Both proofs use a computer: five (or, with an involution, three or four) pairwise compatible Desarguesian stars are
reduced to a finite list of cases up to GL(7,2), the list is proved complete by an orbit count, and in each case the
remaining lines are shown not to partition into planes (with an involution: not into orbits of planes, so no
invariant completion exists). The paper also gives a fractional design with eight prescribed
Desarguesian stars, so the linear relaxation alone cannot prove Theorem 1.

Preprint v1, 30 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25789222](https://doi.org/10.5281/zenodo.25789222). Hexagon: [2612.12220](https://hexagonmath.org/2612.12220).
Prepared with AI assistance: the mathematics and the first programs were found by OpenAI's Codex; Anthropic's Claude
wrote the independent recheck, the Lean formalisation and the text, as described in the paper's acknowledgements.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 6 (integer certificates exclude a completion) and the first part of Lemma 8 (an involution fixes a 4-space and exactly one block in it; Lemma 8 is due to Braun, Kiermaier and Nakić) | **formalised in Lean 4 with Mathlib**, standard axioms only |
| Lemmas 3-5: star counts, the 35,739 cases and their completeness | computed twice by programs that share no code (`verify/proof`, `verify/recheck`); completeness by orbit count (sum 129,341,980) |
| Theorem 1: no completion in any of the 35,739 cases | exact integer certificates, after branching in a few cases, found and checked twice, independently: 35,956 by `verify/proof/verify.cpp`, and by `verify/recheck/lp_check.py` (3 cases need branching) |
| Theorem 2: the 1043 and 25 star sets, the 870 and 148 pairs with an involution, and the searches for invariant completions | `verify/proof` (Codex's searches); independently `verify/recheck`: 739 orbit exact-cover problems, each closed by at least one of CP-SAT (710) and a fixed-block split with dancing links (709, 343,118 subproblems) |
| Proposition 9 (fractional design with eight stars) | exact rational arithmetic, twice (`verify/proof/eight.py`, `verify/recheck/fractional_check.py`) |
| Lemma 3 (55,552 Desarguesian spreads; the count is in McDonough, Shaw and Topalova) | proved in the paper; both programs also enumerate them |

The recheck programs are mutation-tested: 32 planted errors (wrong counts, a wrong compatibility rule, a lax
certificate, a truncated search, a dropped choice, a lost column, a cover reported as closed, a record filed under the wrong case, ...) are all rejected.

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/proof/`: Codex's programs and logs (`replay.sh` replays them and compares each log with the shipped one,
  byte for byte except the CPU timings of the last search).
- `verify/recheck/`: Claude's independent programs, their outputs and progress records, and the mutation suites.
- `verify/run_all.sh`: the cheap checks of both theorems; `expected.txt` is its output.
- `lean/`: the formal proofs of Lemma 6 and the first part of Lemma 8. See `lean/README.md`.

See `verify/README.md` for each program.

## Reproduce

Requirements: a C++17 compiler, Python 3.11 or later with numpy, scipy and ortools, a POSIX shell with `timeout`, and a
LaTeX installation. The Python checks use assertions and refuse to run under `python3 -O`.

```
cd verify && ./run_all.sh > out.txt && diff out.txt expected.txt   # about 6 minutes, one core
sh proof/replay.sh main                                       # Theorem 1, Codex's run: at most 30 minutes
sh proof/replay.sh symmetry && sh proof/replay.sh last        # Theorem 2, Codex's runs: about 3.5 hours
cd recheck && python3 lp_check.py run                         # Theorem 1, full recheck: about 10 minutes
sh run_thm2_all.sh && python3 thm2_verdict.py                 # Theorem 2, full recheck: about 14 hours
cd ../../paper && latexmk -pdf note.tex
```

`enum.cpp` generates `planes.txt` and `reps_planes.txt`, which the Python checks read, so `run_all.sh` (or `./enum`)
comes first. Set `PYTHON` to choose the interpreter. The full rechecks are resumable and their progress records ship with the results (`progress/` for Theorem 1,
`progress-split/` and `progress-thm2/` for Theorem 2): with them in place the run commands only report; delete them to
rerun from scratch. `replay.sh last` runs three searches in parallel. For the Lean proofs see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
