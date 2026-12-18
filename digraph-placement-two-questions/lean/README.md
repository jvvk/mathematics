# Lean formalisation: two questions on Digraph placement

Lean 4 (v4.36.0) with Mathlib (v4.36.0). Lemma 1, Theorem 2 and Theorem 3 of the note are formalised in full, with
Lemmas 4 and 5 except two steps that the formal proof does not need (see "Not formalised" below). Every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`;
`CheckClaims.lean` restates each headline result and prints its axioms (`axiom-validation.txt`).

Files:

- `LeanProofs/DigraphPlacement/Core.lean`: a small core of short partisan games and Digraph placement positions,
  also used by the Lean project of `digraph-placement-nimbers`.
- `LeanProofs/DigraphPlacementTwoQuestions.lean`: Section 3 (Lemma 1, Theorem 2) and Lemmas 4 and 5.
- `LeanProofs/DigraphPlacement/OneBlue/`: Theorem 3 (new in version 3 of the note's folder). `Numbers.lean` (the
  dyadic numbers that occur, as explicit games, ordered as rationals), `Values.lean` (the value of a one-blue
  position from its options), `Classify.lean` (every one-blue value is listed), `Distinct.lean`, `Constructions.lean`
  (the positions of the note's constructions) and `Theorem3.lean` (the theorem as stated, and the count).

Conventions. Mathlib has no combinatorial game theory, so `Core.lean` builds the part used here from scratch:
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

In Lean `Tsw a b t` is the note's `T(a, b, t + 1)`, so `t` starts at `0`. For Theorem 3 the listed values are the
type `OBV`: `num z` for a number `z` of type `DNum` (`int n` is the integer `n`, and `half a j` is
`−a + 2^-(j+1)`), and `sw a b t` for `T(a, b, t + 1)`. `OBV.Valid` picks out the list: integers `n ≤ 1` (so `1`,
the case `j = 0` of `2^-j`, then `0` and `−m`), every `half a j`, and `sw a b t` with `a ≤ b`. `OBV.rc` is the
least number of reds the note gives: `j`, `1`, `m + 1`, `m + j − 1` and `b + t`. `OneBlue c S v` says that `v` is
the only blue vertex of `S`, and `reds c S` counts the red vertices.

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
| Lemma 4 (4), its consequences: distinct triples give distinct switches, and no switch is a number | `Tsw_inj`, `Tsw_ne_num` (via `Tsw_incomp_iff`) |
| Lemma 5, first sentence: `G ≤ −a'` | `rev_le` |
| The value of a one-blue position from its options (the steps of the proof of Theorem 3 that use Lemma 5) | `number_core`, `switch_core` |
| Theorem 3: every position with one blue vertex equals a listed value, and has at least its least number of reds | `theorem3_list` (by `classify`) |
| Theorem 3: the listed values are pairwise distinct | `theorem3_distinct` |
| Theorem 3: the constructions; each listed value is a one-blue position with exactly its least number of reds | `theorem3_realise` |
| Theorem 3: so these are the least numbers of reds | `theorem3_least` |
| Theorem 3, last sentence: the values with at most `k` reds are `C(k+3,3) + k` distinct games | `theorem3_values`, `theorem3_count`, `mem_listK` |
| The count identity `(k+1) + 1 + (k−1) + C(k+1,2) + Σ_{b<k} (b+1)(k−b) = C(k+3,3) + k` | `count_identity` |

`theorem3_values k` is the closing sentence in one statement: every one-blue position with at most `k` reds equals
a member of the explicit finite set `listK k`, every member is such a position, distinct members are distinct games,
and `listK k` has `C(k+3,3) + k` elements.

Not formalised: the remark that `f_c(X) = f(X)` whenever `f(X) ≤ 6`, a computation (`../verify/`); the claim of
Lemma 4 (4) that each `T(a,b,t)` is in canonical form (its consequences are proved, as above); and the second
sentence of Lemma 5, the bypass of reversible options, which the proof of Theorem 3 replaces by a direct comparison
in the recursive order (`switch_core`).

## Routes that differ from the note

The proofs follow the note's induction, with three shortcuts.

- Distinctness (Lemma 4 (4)) does not use canonical forms. `T(a,b,t)` is incomparable with `−c` exactly when
  `a ≤ c ≤ b` (`Tsw_incomp_iff`). So equal switches have the same `a` and `b`, Lemma 4 (2) then fixes `t`, and a
  switch is incomparable with the integer `−a`, which no number is.
- The least numbers of reds do not use birthdays. The induction that classifies the values (`classify`) also
  carries the bound "reds ≥ the least red count of the value".
- The steps that use Lemma 5 are proved directly from the recursive order, without the bypass rule, and the
  numbers are handled through the few dyadic forms that occur (`DNum`, ordered as rationals by `game_le_iff`)
  rather than through the general simplest-number theorem.

For `f_sc(n) ≥ n + 1` the note orders all `n` vertices of an `n`-vertex realisation into an acyclic run; the Lean
proof uses only the first vertex of the run, which has no out-neighbour, so it reaches nothing and the digraph is
not strongly connected.

## Build

The mutation runner needs Python 3.11 or later (`tomllib`).

```
lake exe cache get                                  # Mathlib build cache
lake build                                          # compiles the proofs
lake env lean CheckClaims.lean                      # restates each headline result and its axioms
cd scripts && python3 mutate.py mutants.toml        # 28 false variants, each rejected
```

The mutation suite (`scripts/mutants.toml`, runner `scripts/mutate.py`) compiles a mutated copy of one file for
each of 28 false statements. Twelve concern Section 3 and Lemmas 4-5: the hub lemma without its hypothesis, no
extra vertex in Theorem 2, `f(n) = n + 1`, `f_sc(n) = n`, `f_sc(n) = n + 1` already for `n ≥ 1`, `f_c(0) = 2`,
`f_sc(0) = 3`, Lemma 4 (1) without `a ≤ b`, Lemma 4 (2) reversed, Lemma 4 (3) with `b' ≤ b`, Lemma 5 with `a' ≤ a`,
and a count one too large. Sixteen concern Theorem 3: the order of the dyadic numbers made strict; Lemma 5 with
a switch option left unbounded, or with `a' ≤ a`; a wrong value for a position with only red vertices; least red
counts one off for `−m + 2^-j` and for `T(a,b,t)` (in the classification and in `OBV.rc`); the wrong value for
each of the three constructions; `T(a,b,t)` incomparable with `−c` only for `a ≤ c < b`; "a switch is not a
number" with `a ≤ b + 1` (`{−1 | 0} = −1/2`); distinctness without validity of one side; a list with one integer
too many; and a count one too large. Every mutant is rejected and the untouched files compile (`mutation-validation.log`).

`SOURCE-SNAPSHOT.json` records the source commit; `build-validation.log` is the isolated build.

## PaperLib

The development project's lakefile also declares PaperLib, vendored files of google-deepmind/formal-papers
under the Apache License 2.0 (`NOTICE`, `LICENSES/`), and the TauCeti package they need. Nothing in
`LeanProofs/` imports them; they are shipped unchanged so that the lakefile is the one that was validated, and
`lake build` (default target `LeanProofs`) does not compile them.
