# Lean 4 formalisation

Lean 4 v4.36.0, Mathlib v4.36.0. Everything the paper proves is formalised: the game itself, the strategy of
Section 3, Lemmas 4 to 6, Theorem 1 and Corollary 2, for every n. Only standard axioms are used
(`axiom-validation.txt`), and there is no `sorry`.

## The statement

`Game.lean` defines the 1 × n board (edges `vert j`, `top b`, `bot b`), the rule that a player who completes a
box moves again, and `Guar n goal st`: from position `st` the first player can make sure, whatever the second
player does, that the game ends in a position satisfying `goal`. It is the usual inductive definition over the
finite game tree (one legal edge at P1's nodes, every legal edge at P2's).

| Paper | Lean (`LeanProofs/MisereDotsBoxes/`) |
|---|---|
| Theorem 1 | `theorem1 : Guar n (fun st => st.s1 ≤ (n - 1) / 4) start` (`Main.lean`) |
| Corollary 2, first part | `corollary_three` (n = 4, 7, 8, n ≥ 10: `s1 < ⌊(n-1)/3⌋`), `floor_four_lt_floor_three_iff` |
| Corollary 2, second part | `corollary_margin` (P2's boxes minus P1's is at least `n - 2⌊(n-1)/4⌋`) |
| Φ after move 1 = ⌊(n−1)/4⌋ | `phi_after_first_move` |
| Lemma 4, part 1 | `Inv` (`Board.lean`), kept by every reply in `Strategy.lean` |
| Lemma 4, part 3 | `newBoxes_int_zero`, `newBoxes_boundary`, `answer_cash` |
| Lemma 5 (cutting a run) | `runPairs_set_le`, `runPairs_set_lt` (`Runs.lean`) |
| Lemma 6 | `answer_vert`, `answer_hor`, `answer_cash`, `complete_good`, `freeMove`, `good_guar` |
| Phase II, the counting of CDDL | `phase2_safe`, `phase2` (`Phase2.lean`) |

## Routes that differ from the paper

- The sum `∑_s ⌈a_s/2⌉` is counted on the undrawn interior edges: a run of a attackable boxes is a run of
  a + 1 undrawn interior edges, so the sum is the number of undrawn interior edges of even rank in their run
  (`runPairs`). Rule (R1) then reads "draw the side of even rank", which is the paper's rule for odd and
  even i.
- Lemma 4, part 2 is not stated separately: the proof only uses that under part 1 a non-end box with both
  sides undrawn has h = 0 (`hz_zero_of_inv`).
- Phase II's count is a bijection between undrawn edges and incomplete boxes, with whose turn it is
  carried as a parity invariant (`Par`).

Not formalised: Section 5 (the exact search for n ≤ 12 and the conjecture) is computational and stays in `verify/`.

## Build

```
lake exe cache get        # Mathlib's prebuilt files
lake build                # the whole project
lake env lean CheckClaims.lean
```

`CheckClaims.lean` prints the statement and the axioms of each named result; `axiom-validation.txt` is its output
from the isolated release build, and `build-validation.log` is that build's log. `SOURCE-SNAPSHOT.json` records the
source commit and a SHA-256 hash of every file. The project shares its configuration with the author's other Lean
work: the `PaperLib` folder (vendored Apache-2.0 modules, see `NOTICE`) and the TauCeti requirement are part of that
configuration, and nothing here imports them.

## Mutation test

18 false variants, all rejected (`mutation-validation.log`):

- 16 statement mutants (`scripts/mutants.toml`, each checked on a copy of its file): the bound of Theorem 1 two
  ways, the Corollary's range and margin, the first move and the potential it leaves, rule R1 with the odd-rank
  side, the free move's effect on Q, Lemma 5 (two), Lemma 4 part 3 on which edges complete a box (two), the
  cashing step of Lemma 6, the parity invariant and Phase II's safe edge, and the edge count 3n + 1.
- 2 definition mutants (`scripts/rules_mutants.toml`, applied in place, then the project is rebuilt): the
  potential as ⌊Q/2⌋ instead of ⌈Q/2⌉, and the game without the extra move after a completion.

```
cd scripts
python3 mutate.py mutants.toml
python3 mutate.py rules_mutants.toml
```
