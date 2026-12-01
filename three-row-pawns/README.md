# Removing pawns on three rows: the second player wins only on the 3 × 3 board

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Left: a 3 by 7 board of pawns, then the same board after the first player removes the four top-row pawns on the right, leaving three full columns and four two-pawn columns, a second-player win. Right: a grid of the second-player wins with three full columns and equal numbers of B-only and C-only columns, by the number b of B-only columns and the number d of two-pawn columns, up to 39: an eventually periodic pattern whose left edge (b = 0) is filled at every even d"></p>

<p align="center"><b>Pawns stand on a 3 × n grid; a move removes any pawns from one row or one column. For every odd n ≥ 5 the first player wins by clearing the top row from n − 3 columns, so the 3 × 3 board is the only second-player win with three rows.</b><br><sub>witzar, Removing pawns – the game, MathOverflow 186096 (2014): the odd × odd case.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A pawn stands on every point of an m × n grid. Two players alternately remove a nonempty set of pawns lying in one row or in one column (gaps allowed); the player who cannot move loses. This is the two-dimensional Nim of Eggleton, Fraenkel and Rothschild, rediscovered on MathOverflow; boards with an even side are settled by symmetry, 3 × 3 is a second-player win, and for odd × odd boards only small cases had been computed (Ferry 2002 gave the opening on 3 × 5).

- **Theorem.** On the 3 × n board the second player wins if and only if n = 3. For odd n ≥ 5 a winning first move removes the pawns of one row from n − 3 columns.
- **Key step.** Three full columns plus any even number of two-pawn columns {B, C} is a second-player win.
- **Proof.** In the family of positions with at most three columns holding a top-row pawn (closed under moves), the second-player wins are described exactly by an eventually periodic rule: 35 cores, 144 diagonals c − b = const, periods dividing 24. That this rule is independent (no move stays inside it) and absorbing (every other position moves into it) is a statement of Presburger arithmetic, decided by Z3 for all values of the parameters; by induction on the number of pawns it is then the set of second-player wins.
- **Checks.** The rule agrees with an exact game solver on all 93,537,258 positions with at most 320 pawns; the solver agrees with an independent full-game solver; the checker's elimination of the move parameters agrees with a literal enumeration of moves; planted errors in the solver, the rule, the audit and the Z3 checker are rejected.

Preprint v1, 1 December 2026, not peer reviewed; open problem solved for three rows (computer-assisted). Zenodo: [doi:10.5281/zenodo.24701687](https://doi.org/10.5281/zenodo.24701687), identical to this folder at the tag `three-row-pawns-v1`. There is no Lean formalisation in this version; the Z3 certificate is the proof of the key step.

AI use: Claude (Anthropic) found the reduction to the cores, wrote the solvers and the audit programs, observed the periodic structure and wrote the paper. Codex (OpenAI) built the periodic rule from the solver's output and wrote the Z3 checker, and proved the one-top-row-column case by hand. The author is responsible for the content.

## Contents

- `paper/`: `pawns.tex`, `pawns.pdf`.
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
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
