# Lean formalisation: the nimber *n needs 2n vertices

Lean 4 (v4.34.0) with Mathlib, two files: `LeanProofs/DigraphPlacement/Core.lean` (a small core of short partisan
games and Digraph placement positions, also used by the Lean project of `digraph-placement-two-questions` from its
version 2) and
`LeanProofs/DigraphPlacementNimbers.lean` (the note). Every theorem below depends only on `propext`,
`Classical.choice` and `Quot.sound`; the note's file prints the axioms of its headline results when it is compiled,
and `CheckClaims.lean` restates them.

Coverage: the main results in full: the run lemma (Lemma 2), both vertex bounds of Theorem 1, the stack
construction, and `f(*n) = 2n`. Not formalised: the background the note recalls from the literature (Clow and
McKay's universality theorem and their birthday results, the bypass rule for reversible options, the nimber sum
`*i + *k = *(i XOR k)`, used only through its consequence that distinct nimbers are incomparable, which is proved
directly), and the remark on other rulesets.

Conventions. Mathlib v4.34 has no combinatorial game theory, so `Core.lean` builds the part the note uses from
scratch: short games `SGame` with lists of left and right options; Conway's recursive order `le` (`G ≤ H` iff no
left option `G^L` has `H ≤ G^L` and no right option `H^R` has `H^R ≤ G`), which is the standard equivalent of the
note's definition through the outcome of `G − H` (Siegel, *Combinatorial Game Theory*, Chapter II), so sums of games
are not needed; `Equiv` (`≤` both ways) for equality of games; `nim n`; negation `neg`. A position is a finite vertex
set `S` of a type `V` with a colouring `c : V → Bool` (`true` = blue = Left) and an arc relation `adj`; a move at `v`
deletes `v` and its out-neighbours (`move`), and `game c adj S` is the position as a game. Left runs are the
inductive predicate `LRun c adj S k` (Left can make `k` moves in a row, Right passing), which replaces the note's
`λ(P) ≥ k`.

| Note | Lean | File |
|---|---|---|
| Conway's order, `≤` reflexive and transitive, equality of games | `SGame.le`, `le_refl`, `le_trans`, `Equiv` | `Core.lean` |
| Distinct nimbers are incomparable | `nim_incomp` | `Core.lean` |
| `−*n = *n` | `neg_nim` | `Core.lean` |
| Swapping colours negates the game | `game_not` | `Core.lean` |
| (M): deleting vertices never lengthens runs; a run uses one blue vertex per move | `LRun.mono`, `LRun.le_card` | `Core.lean` |
| **Lemma 2**: `P ≤ *m` and `P ≰ *j` with `j < m` give a Left run of `j + 1` | `run_lemma` | `DigraphPlacementNimbers.lean` |
| Theorem 1, lower bound: a game equal to `*n` has at least `n` blue and at least `n` red vertices (and a Left run of `n`) | `blue_ge`, `red_ge`, `nim_needs` | `DigraphPlacementNimbers.lean` |
| The Clow-McKay stack of `n` blue-red pairs equals `*n` | `stack_equiv` | `DigraphPlacementNimbers.lean` |
| **Theorem 1**: `f(*n) = 2n`, the least number of vertices of a game equal to `*n` | `f_nim` (`IsLeast`) | `DigraphPlacementNimbers.lean` |

`f_nim` quantifies over every finite vertex type, colouring and arc relation (`RealisesNim n k`), so the lower bound
applies to every Digraph placement position, and it holds for every `n ≥ 0` (for `n = 0` both sides are `0`).

## Build

The mutation runner needs Python 3.11 or later (`tomllib`).

```
lake exe cache get                                  # Mathlib build cache
lake build                                          # compiles both files and prints the axiom audit
lake env lean CheckClaims.lean                      # restates each headline result and its axioms
cd scripts && python3 mutate.py mutants.toml        # eleven false variants, each rejected
```

The mutation suite (`scripts/mutants.toml`, runner `scripts/mutate.py`) compiles a mutated copy of the file for
each of eleven false statements: off-by-one runs, the hypothesis `P ≤ *m` dropped, wrong vertex counts on either
colour, `f(*n) = 2n ± 1`, the stack equal to `*(k + 1)`, the stack without its partner arcs, negation not reversing
the order, nimbers comparable, and a run longer than the blue vertex count. Every mutant is rejected and the
untouched files compile (`mutation-validation.log`).
