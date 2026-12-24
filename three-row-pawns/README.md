# Removing pawns on three rows: the second player wins only on the 3 × 3 board

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Left: a 3 by 7 board of pawns, then the same board after the first player removes the four top-row pawns on the right, leaving three full columns and four two-pawn columns, a second-player win. Right: a grid of the second-player wins with three full columns and equal numbers of B-only and C-only columns, by the number b of B-only columns and the number d of two-pawn columns, up to 39: an eventually periodic pattern whose left edge (b = 0) is filled at every even d"></p>

<p align="center"><b>Pawns stand on a 3 × n grid; a move removes any pawns from one row or one column. For every odd n ≥ 5 the first player wins by clearing the top row from n − 3 columns, so the 3 × 3 board is the only second-player win with three rows.</b><br><sub>witzar, Removing pawns – the game, MathOverflow 186096 (2014): the odd × odd case.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A pawn stands on every point of an m × n grid. Two players alternately remove a nonempty set of pawns lying in one row or in one column (gaps allowed); the player who cannot move loses. This is the two-dimensional Nim of Eggleton, Fraenkel and Rothschild, rediscovered on MathOverflow; boards with an even side are settled by symmetry, 3 × 3 is a second-player win, and for odd × odd boards only small cases had been computed (Ferry 2002 gave the opening on 3 × 5).

- **Theorem.** On the 3 × n board the second player wins if and only if n = 3. For odd n ≥ 5 a winning first move removes the pawns of one row from n − 3 columns.
- **Key step.** Three full columns plus any even number of two-pawn columns {B, C} is a second-player win.
- **Proof.** In the family of positions with at most three columns holding a top-row pawn (closed under moves), the second-player wins are described exactly by an eventually periodic rule: 35 cores, 144 diagonals c − b = const, periods dividing 24. That this rule is independent (no move stays inside it) and absorbing (every other position moves into it) is a statement of Presburger arithmetic, decided by Z3 for all values of the parameters; by induction on the number of pawns it is then the set of second-player wins.
- **Checks.** The rule agrees with an exact game solver on all 93,537,258 positions with at most 320 pawns; the solver agrees with an independent full-game solver; the checker's elimination of the move parameters agrees with a literal enumeration of moves; planted errors in the solver, the rule, the audit and the Z3 checker are rejected.

Preprint v2, 1 December 2026 (v1: 1 December 2026), not peer reviewed; open problem solved for three rows (computer-assisted). Version 2 adds a Lean 4 formalisation that proves the key step and the theorem for $`n = 3`$ and every odd $`n \ge 5`$ without Z3: on positions with at most three top-row columns the second-player wins are exactly the periodic rule, three full columns plus an even number of two-pawn columns is a second-player win, $`3 \times 3`$ is a second-player win and odd $`n \ge 5`$ is a first-player win; $`n = 1`$ and even $`n`$ (symmetry arguments) are not formalised; the mathematics and the paper are unchanged (its title page still names v1). Zenodo: [doi:10.5281/zenodo.24719180](https://doi.org/10.5281/zenodo.24719180) (v1: [doi:10.5281/zenodo.24701687](https://doi.org/10.5281/zenodo.24701687)), identical to this folder at the tag `three-row-pawns-v2`. Hexagon: [2612.05640](https://hexagonmath.org/2612.05640).

AI use: Claude (Anthropic) found the reduction to the cores, wrote the solvers and the audit programs, observed the periodic structure and wrote the paper. Codex (OpenAI) built the periodic rule from the solver's output and wrote the Z3 checker, and proved the one-top-row-column case by hand. Claude wrote the Lean formalisation (the core files are generated from `candidate.json` by Claude's script). The author is responsible for the content.

## Contents

- `paper/`: `pawns.tex`, `pawns.pdf`.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. It defines the game on multisets of columns and its P-positions, and proves: on positions with at most three top-row columns the P-positions are exactly the rule $`Q`$ of `candidate.json` (independence and absorption on each of the 35 cores, for all parameter values, as in Proposition 6), Theorem 2, the $`3 \times 3`$ board is a P-position, and for every odd $`n \ge 5`$ the $`3 \times n`$ board is an N-position by the stated move. So the key step no longer rests on Z3. Not formalised: $`n = 1`$ and even $`n`$ in Theorem 1 (the symmetry arguments recalled in the note), and Lemma 3, Lemma 7 and Remark 8 as separate statements. Standard axioms only; eleven false variants (eight statements, three wrong versions of $`Q`$) all rejected. The core files are generated from `candidate.json` (the generator is not in this folder) and checked by Lean as they stand. `lean/README.md` maps the Lean names to the note.
- `verify/` (Python 3.11 or later, a C++17 compiler; `z3-solver` for the certificate).
  - `cores.cpp`: exact solver; `./cores T` lists every second-player win with at most three top-row columns and at most T pawns.
  - `three.py`: an independent solver of the full 3-row game (multisets of columns up to row permutations, Grundy values); `crosscheck.py` compares the two and checks the 3 × n values for n ≤ 9 and the unique winning first move for n = 5, 7, 9.
  - `certificate/candidate.json`: the periodic rule Q; `certificate/checker.py` (Codex): the Z3 proof, for all parameters, that Q is independent and absorbing and contains three full columns plus every even number of {B, C} columns; `certificate/check_reply.py`: compares the checker's elimination of the row-move parameters with a literal enumeration of every move, on every position with at most 30 pawns; `requirements.txt`.
  - `audit_Q.py`: evaluates Q from the JSON and compares it with the solver on every position up to T pawns (shares no code with the checker).
  - `run_all.py`: everything; `--full` adds T = 320, the move-elimination check and the Z3 certificate (about fifteen minutes).
  - `mutants/verify.toml` (six planted errors in the solver, the audit, the rule's data and the independent solver), `mutants/reply.toml` (three in the row-move elimination) and `mutants/certificate.toml` (two in the Z3 checker; last run in `mutants/certificate-run.log`), run with `mutate.py`. A variant counts as rejected only on a nonzero exit with the expected diagnostic (an `AssertionError` traceback line, or `CERTIFICATE FAIL`); a crash of any other kind is inconclusive.

## Reproduce

```
cd verify
pip install -r certificate/requirements.txt
python3 run_all.py --full
python3 mutants/mutate.py mutants/verify.toml
python3 mutants/mutate.py mutants/reply.toml
python3 mutants/mutate.py mutants/certificate.toml
cd ../paper && latexmk -pdf pawns.tex
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml && python3 mutate.py mutants_qdefs.toml && cd .. && lake build
```

The Lean build compiles about 34,000 generated lines (about twelve minutes on the author's machine, `lean/build-validation.log`); the second mutation suite rebuilds two core files per variant, and the final `lake build` restores them.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
