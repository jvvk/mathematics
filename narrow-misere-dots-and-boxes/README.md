# Narrow misère Dots-and-Boxes: the first player completes at most ⌊(n−1)/4⌋ boxes

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A 1 by 9 strip of boxes in three stages: after the first player opens with the second vertical edge, a run of five attackable boxes is shaded; the second player attacks box 3 and the first player cuts its right side; the second player cashes box 3, the first player takes it and splits the run. Beside it a table: the optimal number of boxes the first player must take for n from 1 to 12 is floor((n-1)/4), below the 2015 bound floor((n-1)/3) at n = 4, 7, 8 and from 10 on"></p>

<p align="center"><b>In misère Dots-and-Boxes the player who completes fewer boxes wins. On a 1 × n strip the first player never needs to complete more than ⌊(n−1)/4⌋ boxes, so the second player cannot force the ⌊(n−1)/3⌋ of the 2015 strategy. The proof is a potential that counts the second player's remaining threats.</b><br><sub>Collette, Demaine, Demaine and Langerman, Narrow misère Dots-and-Boxes, Games of No Chance 4 (2015), Open Problem.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Two players take turns drawing unit edges on a 1 × n board of boxes; completing a box earns it and forces another move, and the player with fewer boxes wins. Collette, Demaine, Demaine and Langerman showed that the first player (P1) wins, with a strategy that completes at most ⌊(n−1)/3⌋ boxes, and asked whether the second player (P2) can force P1 to complete that many.

- **Theorem.** P1 has a strategy that completes at most ⌊(n−1)/4⌋ boxes against every P2. It is the 2015 strategy with its free choices fixed: open with the second interior edge; answer an attack on the i-th box of a run of attackable boxes on its right side if i is odd and its left side if i is even; use free moves to defuse half-built traps, then to split runs. The potential ⌈(P + Σ⌈a/2⌉)/2⌉ (P pending boxes, a attackable boxes per segment) never increases and falls with every box P1 takes.
- **Corollary.** The answer to the 2015 question is no for n = 4, 7, 8 and every n ≥ 10.
- **Computation.** Exact search shows ⌊(n−1)/4⌋ is optimal for n ≤ 12, and the misère margin is n − 2⌊(n−1)/4⌋ for n ≤ 10.
- **Conjecture.** P2 can force ⌊(n−1)/4⌋ for every n.

Preprint v2, 18 December 2026 (v1: 30 November 2026), not peer reviewed; open problem solved (the matching lower bound is conjectured). Zenodo: [doi:10.5281/zenodo.25379416](https://doi.org/10.5281/zenodo.25379416), identical to this folder at the tag `narrow-misere-dots-and-boxes-v2` (v1: [doi:10.5281/zenodo.24688160](https://doi.org/10.5281/zenodo.24688160)). Hexagon: [2612.03853](https://hexagonmath.org/2612.03853).

Version 2 adds a Lean 4 formalisation of Theorem 1 and the Corollary for every n (`lean/`), with the game itself defined in Lean; standard axioms only, 18 false variants rejected. The mathematics is unchanged. Section 5 (the exact search and the conjecture) is not formalised.

AI use: the values, the tie-breaking rule and the potential were found by Claude (Anthropic) by computer search and proved by hand. Codex (OpenAI) checked the proof independently (five local repairs followed), wrote the independent programs in `verify/independent/` without reading the author's code, and searched for prior work. Claude wrote the Lean formalisation. The author is responsible for the content.

## Contents

- `paper/`: `dotsboxes.tex`, `dotsboxes.pdf`.
- `verify/` (Python 3.11 or later, standard library only, and a C++17 compiler). The checks below exit nonzero on failure; Codex's two calculators in `independent/` print values, which `independent_check.py` validates.
  - `solve.cpp`: exact values for n ≤ 10 (P1 minimising her boxes against a P2 maximising them, and the misère margin); `solve_packed.cpp`: the same value for one n with a packed table, required to equal ⌊(n−1)/4⌋ (n = 12 takes about 12 minutes and 4.4 GB).
  - `brute.py`: brute force over all edge sets, n ≤ 6.
  - `strategy.cpp`: plays the paper's strategy (leftmost edge wherever it leaves a choice) against every P2 for n ≤ 10, checks Lemma 4 and Lemma 6 after every P2 turn and that P1 completes nothing in Phase II, and confirms the worst case ⌊(n−1)/4⌋.
  - `formula.cpp`: at each of the 53,172 Phase I positions the strategy meets for n ≤ 9 (same leftmost choices), the exact value with P1 then playing freely equals ⌈Σ⌈(a+p)/2⌉/2⌉.
  - `independent/` (Codex): `check.cpp` (optimum for n ≤ 8; the strategy with every permitted free choice for n ≤ 9, with its own assertions), `raw_solver.py` (labelled-edge minimax, n ≤ 6), and `independent_check.py`, which runs both, requires the stated values, and reports crashes separately from rejections.
  - `run_all.py`: runs everything (under a minute); `mutants/claims.toml` (seven wrong strategies, potentials, formulas or game rules) and `mutants/independent.toml` (two planted errors in the independent programs), run with `mutate.py`: nine false variants, all rejected.

- `lean/` (Lean 4 v4.36.0, Mathlib v4.36.0): Theorem 1 and the Corollary for every n, the game included; see [`lean/README.md`](lean/README.md).

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
python3 mutants/mutate.py mutants/independent.toml
c++ -O2 -std=c++17 -o solve_packed solve_packed.cpp && ./solve_packed 12   # optional
cd ../paper && latexmk -pdf dotsboxes.tex
```

The Lean project builds with `cd lean && lake exe cache get && lake build && lake env lean CheckClaims.lean`; its mutation suites are in `lean/scripts/` (see `lean/README.md`).

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
