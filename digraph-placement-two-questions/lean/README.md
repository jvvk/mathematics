# Lean formalisation: two questions on Digraph placement

Lean 4 (v4.34.0) with Mathlib, two files: `LeanProofs/DigraphPlacement/Core.lean` (a small core of short partisan
games and Digraph placement positions, also used by the Lean project of `digraph-placement-nimbers` from its
version 2) and
`LeanProofs/DigraphPlacementTwoQuestions.lean` (this note). Every theorem below depends only on `propext`,
`Classical.choice` and `Quot.sound`; the note's file prints the axioms of its headline results when it is compiled,
and `CheckClaims.lean` restates them.

Coverage: **Lemma 1 and Theorem 2 (Section 3, connected realisations) in full; Section 4 (one blue vertex) in part**:
Lemma 4 (1)-(3), Lemma 5 (its inequality) and the arithmetic of the closing count identity. Theorem 3 itself is not
formalised, nor is the computational remark at the end of Section 3.

Conventions. Mathlib v4.34 has no combinatorial game theory, so `Core.lean` builds the part used here from scratch:
short games `SGame` with lists of options; Conway's recursive order `le` (`G ≤ H` iff no left option `G^L` has
`H ≤ G^L` and no right option `H^R` has `H^R ≤ G`), the standard equivalent of the note's definition through `G − H`
(Siegel, *Combinatorial Game Theory*, Chapter II), so sums of games are not needed; `Equiv` (`≤` both ways) for
equality of games; negation. A position is a vertex set with a colouring (`true` = blue = Left) and an arc relation;
a move at `v` deletes `v` and its out-neighbours. Strongly (weakly) connected means every vertex reaches every other
along arcs inside the vertex set, forwards (in either direction) (`SConn`, `WConn`). `Real X k`, `RealSC X k` and
`RealWC X k` say that `X` equals a position, a strongly connected position, a weakly connected position on `k`
vertices; `f`, `f_sc`, `f_c` are the least such `k` (`IsLeast`). `f_c(0)` and `f_sc(0)` are taken over nonempty
positions (the empty digraph is `0`; the note excludes it implicitly). "Every value" means every value of a Digraph
placement position: that every short game is one is Clow and McKay's universality theorem, cited by the note and not
formalised.

| Note | Lean |
|---|---|
| Lemma 1 (hub): the hub position equals `G` and is strongly connected | `hub_equiv`, `hub_sconn` |
| Theorem 2: a position not equal to `0` equals a strongly connected position with one more vertex (so `f_sc(X) ≤ f(X) + 1` for `X ≠ 0`) | `sconn_of_ne_zero` |
| Theorem 2, first sentence: every position equals a strongly connected one (four vertices for `0`) | `sconn_realisation` |
| A position equal to `n ≥ 1` lets Left move `n` times in a row | `int_run` |
| `f(n) = n` | `f_int` |
| `f_sc(n) = n + 1` and `f_sc(−n) = n + 1` for `n ≥ 2` | `f_sc_int`, `f_sc_negInt` |
| `f_c(0) = 3`, `f_sc(0) = 4`, with the three- and four-vertex examples | `f_c_zero`, `f_sc_zero`, `ex3_equiv`, `ex3_wconn`, `ex4_equiv`, `ex4_sconn` |
| Lemma 4 (1): `T(a,b,t)` is incomparable with `−a` and with `−b` | `T_incomp_a`, `T_incomp_b` |
| Lemma 4 (2): `T(a,b,s) ≤ T(a,b,t)` iff `s ≥ t` | `T_le_T_iff` |
| Lemma 4 (3): `a ≤ b' < b` gives `−b < T(a,b',t)` | `negInt_lt_T` |
| Lemma 5, first sentence: `G ≤ −a'` | `rev_le` |
| The count `(k+1) + 1 + (k−1) + C(k+1,2) + Σ_{b<k} (b+1)(k−b) = C(k+3,3) + k` for `k ≥ 1` (arithmetic only) | `count_identity` |

In Lean `Tsw a b t` is the note's `T(a, b, t + 1)`, so `t` starts at `0`.

Not formalised: Lemma 4 (4) (canonical form, distinctness); the second sentence of Lemma 5 (the bypass rule for
reversible options); Theorem 3 itself, that is, the claim that every one-blue value lies in the list, the
constructions showing that every listed value occurs, the least red counts, and the family sizes that the count
identity adds up. These need canonical forms, simplest numbers and birthdays, which the core does not contain. The
remark on `f_c(X) = f(X)` for `f(X) ≤ 6` is a computation (`../verify/`), not formalised.

Route: for `f_sc(n) ≥ n + 1` the note orders all `n` vertices of an `n`-vertex realisation into an acyclic run; the
Lean proof uses only the first vertex of the run, which has no out-neighbour, so it reaches nothing and the digraph
is not strongly connected.

## Build

The mutation runner needs Python 3.11 or later (`tomllib`).

```
lake exe cache get                                  # Mathlib build cache
lake build                                          # compiles both files and prints the axiom audit
lake env lean CheckClaims.lean                      # restates each headline result and its axioms
cd scripts && python3 mutate.py mutants.toml        # twelve false variants, each rejected
```

The mutation suite (`scripts/mutants.toml`, runner `scripts/mutate.py`) compiles a mutated copy of the file for each
of twelve false statements: the hub lemma without its hypothesis, no extra vertex in Theorem 2, `f(n) = n + 1`,
`f_sc(n) = n`, `f_sc(n) = n + 1` already for `n ≥ 1`, `f_c(0) = 2`, `f_sc(0) = 3`, Lemma 4 (1) without `a ≤ b`,
Lemma 4 (2) reversed, Lemma 4 (3) with `b' ≤ b`, Lemma 5 with `a' ≤ a`, and a count one too large. Every mutant is
rejected and the untouched file compiles (`mutation-validation.log`).
