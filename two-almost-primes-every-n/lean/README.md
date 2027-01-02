# Lean 4: the logical skeleton of Theorem 1 (full interval, existence)

Lean 4.36.0 with Mathlib (revision in `lake-manifest.json`). No `sorry`. Every theorem below depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound` (`axiom-validation.txt`, produced by `CheckClaims.lean`).

What is proved is a conditional implication, as described in Section 14 of the paper: every N >= 2 is a + b with a, b >= 1,
ab squarefree and Omega(ab) <= 4 (N even) or 5 (N odd), **assuming** three hypotheses whose content is the analytic and
computational part of the paper. Sections 11 and 12 (the odd results, Theorems 4-6) are not formalised.

| Paper | Lean name (`LeanProofs/AlmostPrimeSums.lean`, namespace `AlmostPrimeSums`) |
|---|---|
| Theorem 1, first assertion, I = (0, N), existence only | `four_five` (hypotheses `DirectCheck`, a `MiddleCertificate` per block, a `LargeCertificate` in the large range) |
| good m gives the pair (N - hm, hm) with ab = hF | `four_five_of_good` |
| Section 2.2: at most two root classes mod an odd prime p, at most one if p divides N | `card_classes_le_two`, `card_classes_le_one` |
| middle-range certificate implies a good m (Section 8) | `exists_good_of_middle` |
| large-range certificate implies a good m (Section 9) | `exists_good_of_large` |
| the 376 blocks cover the middle range | `block_cover` |
| the ranges meet: 4q^1320 < 5*10^6 and the large range starts inside the last block | `small_to_middle`, `middle_to_large` |

`LeanProofs/EulerAlmostPrime.lean` is the skeleton of the companion Euler 8n+3 paper (J27); its pointwise inequality
lemmas are reused. `PaperLib/` is vendored Apache-2.0 code (see `NOTICE`, `LICENSES/`).

The hypotheses are not instantiated from the program outputs: `DirectCheck` is what `verify/direct.c` checks, and the
certificate structures leave the candidate sets, parameters and weights abstract. Lean checks the deduction from them.

Proof sensitivity: `scripts/mutants.toml` lists 18 planted false variants (weaker bounds, 375 blocks, shifted thresholds,
a wrong parity factor, dropped hypotheses, strengthened conclusions). Each is rejected by Lean with an error in the
mutated file; the control compiles. Logs: `mutation-logs/`.

Reproduce:

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml   # optional, each variant must fail
```
