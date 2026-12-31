# Lean proof sources

Lean 4.36.0; Mathlib is pinned by lake-manifest.json (v4.36.0).
SOURCE-SNAPSHOT.json records the development commit and the hash of every file. Build caches are excluded.

    lake exe cache get
    lake build LeanProofs
    lake env lean CheckClaims.lean
    cd scripts && python3 mutate.py mutants.toml

The first command fetches the pinned Mathlib cache, the second compiles the proofs, the third prints the
statements and axioms of the headline results, and the last runs the mutation tests: each plants one false
statement or hypothesis and checks that Lean rejects the file (about 15 minutes).

**Model.** `MB H A B` and `SW H A B` are inductive: the player owning `A`, to move, wins the Maker-Breaker game
(Breaker owning `B` only blocks) or the strong game (the opponent wins by completing a target; a full board without a
winner is a draw) on the target family `H`. Targets of a tree `G` are the sets `{a, b, c, d}` of paths `abcd`
(`P4 G`). A board `U` is played with `res (P4 G) U` (targets inside `U`) and the cells outside `U` given to Bob.
`Conn G U` says `U` is connected (whenever `U` meets both sides of an edge it contains both ends).

| Paper | Lean (namespace `ConnectFourTrees`) | File |
|---|---|---|
| Corollary 1 (Conjecture 5.1) | `conjecture_5_1`, `conjecture_5_1_subgraph` | `Conjecture.lean` |
| Theorem 1 | `good_of_min` (step: `step`) | `Main.lean` |
| Theorem 2 | `minS_iff_minW` | `Minimal.lean` |
| Theorem 3 | `MinW.deg_le` (cases: `two_arms`, `hub_win`, `arm_defence`) | `Degree.lean` |
| Lemma 1 (adjacent marks) | `adjacent_marks`, rooted form `adjacent_rooted` | `AdjacentMarks.lean` |
| Lemma 2 (useful child) | `useful_child` | `AdjacentMarks.lean` |
| (F1) monotonicity | `MB.mono`, `SW.mono`, `MB.enlarge`, `MB.mono_H` | `Game.lean`, `Components.lean` |
| (F2) composite defence | `defence` | `Defence.lean` |
| (F3) pairing | `edge_pairing`, `mark_pairing` | `Components.lean` |
| (F4) choosing a W move | `comp_rule` | `Components.lean` |
| (F5) local defence | `local_defence`, `ld_tree`, `ld_set` | `Game.lean`, `Strong.lean`, `Tools2.lean` |
| (F6) quick positions | `Quick.sw`, `quick_sw` | `Quick.lean`, `Strong.lean` |
| Spare-vertex argument | `MB.lift`, `MB.spare` | `Spare.lean` |
| Case 1, Case 2 | `case1`, `case2` | `Case1.lean`, `Lower.lean`, `Case2a.lean` to `Case2d.lean` |

Every headline result uses only propext, Classical.choice and Quot.sound (axiom-validation.txt). The folder was
compiled in an isolated build without the development cache (build-validation.log).

The mutation suite passed on 31 December 2026 in the development tree, on the same files (10 mutants, all rejected;
`scripts/connectfourtrees-mutation-run.txt`).
