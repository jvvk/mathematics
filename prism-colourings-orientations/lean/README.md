# Lean formalisation: the whole note

Lean 4 with Mathlib, pinned by `lean-toolchain` and `lake-manifest.json`. The sources are in `LeanProofs/Prism/`;
`CheckClaims.lean` prints each result named in `Report.lean` and its axioms (only `propext`, `Classical.choice`,
`Quot.sound`; see `axiom-validation.txt`). No result is taken as a hypothesis. (Some docstrings in the sources use
working names, such as "Proposition L" and "Lemma free"; the table gives the paper's numbering.)

| Lean names | In the paper |
|---|---|
| `acyclic_iff`, `no_lifted_cycle`, `fwd_or_bwd_of_cycle` | Lemma 1: acyclic iff square-free with no winding cycle |
| `card_gapOK`, `card_fibre`, `card_squareFree_eq`, `card_squareFree` | Lemma 2: `7ⁿ + 1` square-free orientations |
| `card_Wb`, `card_Wfb` | Lemma 3: four orientations wind both ways |
| `fwd_iff`, `card_Wf` | Lemma 5: the ring correspondence; forward winding iff no directed ring path from `H` to `L` |
| `good_colour_iff`, `card_arcs`, `card_red`, `card_grey`, `localR_iff_arcs`, `card_localR_closed` | Lemma 6: good rings with a given colouring, counted arc by arc |
| `localW_existsUnique`, `card_localW_eq_localR`, `sum_rungWeights` | Lemma 7: words and good rings agree colouring by colouring |
| `card_allRed`, `card_allBlue`, `card_goodSet` | Proposition 4: `4ⁿ` good rings |
| `card_Wf_closed`, `card_acyclic` | `W_F = 4ⁿ + 2ⁿ` and formula (2), `α(L_n) = 7ⁿ − 2·4ⁿ − 2ⁿ⁺¹ + 5` |
| `card_colourings` | Section 3: colourings as closed walks of columns, counted by a trace |
| `trace_free` | Lemma 8: type words with a free gap give `(q²−3q+3)ⁿ − (3−2q)ⁿ` |
| `trace_Pw` | Lemma 9: the count `f(w)` for one cyclic word |
| `sum_trace_words` | Lemma 10: the sum over words |
| `card_colourings_closed` | formula (1), the chromatic polynomial, at every positive integer `q` |

Section 3 is written with matrices: the gap condition is the matrix `M = J − T − B + 1` on columns, one matrix per gap
type of the paper's inclusion-exclusion, and the colourings are counted as `trace (Mⁿ)`. The steps are the paper's.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
Mutation suite: `cd scripts && python3 mutate.py mutants.toml` (42 false variants of the stated results, one change each; all rejected, with every control passing; transcript in `scripts/mutation-log.txt`).
