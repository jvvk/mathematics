# Lean formalisation: Fences do not maximise orbits of linear extensions

Lean 4 (v4.36.0) with Mathlib. Every theorem below depends only on `propext`, `Classical.choice` and
`Quot.sound`; `LeanProofs/Orbits516140/Report.lean` prints the axioms of the headline results when it is
compiled, and `CheckClaims.lean` restates them.

Conventions. A linear extension is an order-preserving bijection `α ≃ Fin n` (`LinExt α`), and
`orbitCount α` is the number of orbits of `α ≃o α` on them. A disjoint union of fences is encoded as
`IsFenceUnion α`: the elements can be listed so that comparable elements are adjacent in the list. Every
disjoint union of fences has such a listing (each fence in zigzag order, one after another), so the Lean
hypothesis is no stronger than the paper's and Theorem 2 as formalised implies the paper's statement. The
threshold `J n` is the least `j` with `n ≤ 2^j + j − 1`, as in the paper.

| Paper | Lean | File |
|---|---|---|
| Free action, `f = e/#Aut` | `stabilizer_eq_bot`, `card_linExt_eq`, `orbitCount_eq_div` | `Basic.lean` |
| First case, `n = 8`: `e(Q + •) = 2384`, trivial automorphisms, not a fence union; `Z_4 + Z_2 + 2•` has `f = 2100` | `e_Q1`, `aut_Q1`, `orbits_Q1`, `Q1_not_fenceUnion`, `orbits_F`, `F_isFenceUnion`, `orbits_F_lt_Q1` | `Posets.lean` |
| `Q` and `R` of Theorem 1: `e(Q) = 298`, `e(R) = 1613`, automorphisms, duality | `e_Q`, `aut_Q`, `Q_not_selfDual`, `e_R`, `aut_R`, `R_selfDual` | `Posets.lean` |
| Lemma 1 (`t` disjoint pairs: `2^t e ≤ n!`) | `two_pow_mul_card_linExt_le` | `Fences.lean` |
| `k` isolated points: `k! ≤ #Aut` | `factorial_le_card_aut` | `Fences.lean` |
| A fence union has `t` disjoint pairs and `k` isolated points with `n ≤ 3t + k` | `exists_matching` | `Fences.lean` |
| Proposition 2, in the form `f · 2^t · k! ≤ n!` with `n ≤ 3t + k` | `orbitCount_mul_le` | `Fences.lean` |
| Lemma 4 (Graham's construction: `f ≥ m!`) | `Gr.orbitCount_Gr`, `exists_poset_orbitCount_ge`, `exists_poset_orbitCount_ge'` | `Fences.lean` |
| Inequality (3) and its consequence, for `n ≥ 181` | `factorial_lt` | `Fences.lean` |
| **Theorem 2** for `n ≥ 181` | `fence_union_not_max`, `fence_union_not_max'` | `Fences.lean` |
| Lemma 5 (growth from trees) | `exists_treeOrder`, `exists_addPair`, `Grown.mem`, `Grown.orbitCount_lt` | `Grow.lean` |
| Formula (4), as `e(∑ Pᵢ) · ∏ kᵢ! = (∑ kᵢ)! · ∏ e(Pᵢ)` and as an upper bound for `f` | `card_linExt_sigma`, `card_aut_sigma_le`, `orbitCount_sigma_le` | `Sums.lean` |
| Every poset is the sum of its connected components | `isoSigma`, `conn_part` | `Sums.lean` |
| `f(Z_6 + Z_4 + Z_2 + •) = 54954900`, a fence union (no hypothesis) | `orbits_F13`, `F13_isFenceUnion` | `N13.lean` |
| **Theorem 3**, from the enumerations (hypothesis `Search`) | `orbitCount_le_13`, `orbitCount_eq_13_iff`, `fence_union_max_13` | `N13.lean` |

**What Theorem 3 assumes.** The three theorems on the last line take `H : Search`, a structure with eleven fields that
state the results of the computer enumerations and nothing else. For `k = 3, 5, 7, 8, 9, 10, 11` it says that connected
posets on `k` points have `f ≤ 1, 11, 298, 1613, 9348, 61658, 465590`. For `k = 4, 6` it says that a connected poset is
the fence or has `f ≤ 3, 57`. For `n = 12, 13` it says that some family of orders contains every tree order with
`e ≥ t`, is closed under adding one pair while `e ≥ t`, and has `f < t` throughout (`t = 4227300, 54954900`), which is
what `../verify/n13/grow.cpp` and `second.py` compute. `Search` is a hypothesis, not an axiom, so it does not appear in
the axiom audit; it is visible in the statements that `CheckClaims.lean` prints. Lean does not prove it.

Route and differences from the paper.

- Lemma 1 is proved by injection, not probability: composing with the transposition of one pair maps the
  bijections that respect it injectively onto a disjoint set of bijections, one pair at a time.
- Proposition 2 is used through the matching: in each run of comparable neighbours of the listing, take the
  positions where the run length so far is odd. This gives `n ≤ 3t + k` directly.
- Lemma 4 is proved without the paper's nonempty condition on the subsets (`exists_poset_orbitCount_ge'`,
  `1 ≤ m ≤ 2^j`): it needs only that the full set of tops is one of the subsets. The paper's form
  (`m ≤ 2^j − 1`) follows.
- Inequality (3) goes through `2 (n)_J^3 ≤ 2 n^(3J) < 2^n ≤ 2 (2^t k!)^3`, with a finite check on
  `[181, 255]` and `3(r + 1)^2 + 1 ≤ 2^r` for `r ≥ 8` above it. The threshold 181 is the true threshold of this route.

- Formula (4) is proved by exchanging listings: a linear extension of the sum with an arbitrary listing of each part
  corresponds to an arbitrary listing of the sum with a linear extension of each part (`trade`). For automorphisms only
  the inequality that the proof needs is shown.

Not formalised: Theorem 1 (the exhaustive search over all posets with `n ≤ 11`), the enumerations in `Search`, Lemma 3 in the
form stated (its count of linear extensions is `card_linExt_sigma`), and
the ranges `12 ≤ n ≤ 57` and `58 ≤ n ≤ 180` of Theorem 2, exact computations checked by `../verify/`.

## Build

```
lake exe cache get                                  # Mathlib build cache
lake build                                          # compiles every module and prints the axiom audit
lake env lean CheckClaims.lean                      # restates each headline result and its axioms
python3 scripts/mutate.py scripts/mutants.toml      # 91 mutants, each rejected with a Lean error (compiles a mutated copy per mutant); log in mutation-validation.log
```
