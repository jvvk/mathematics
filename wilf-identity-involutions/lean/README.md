# Lean formalisation

A Lean 4 project (toolchain `leanprover/lean4:v4.34.0`, Mathlib pinned in `lake-manifest.json`) for the whole
argument of the paper. There is no `sorry`, no added axiom and no `native_decide`. `CheckClaims.lean` prints the
axioms of every result listed below, and each depends only on `propext`, `Classical.choice` and `Quot.sound`
(`axiom-validation.txt`, from an isolated build: `build-validation.log`). `SOURCE-SNAPSHOT.json` records the
source commit and a hash of every file.

## The statement

```lean
theorem WilfInvolution.wilf_even_perms (m n : ℕ) (hm : 0 < m) :
    (((2 * n).choose n * u m n : ℕ) : ℤ) =
      ∑ r ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ r * ((2 * n).choose r : ℤ) * (y m r : ℤ) * (y m (2 * n - r) : ℤ)
```

Here `u m n` is the number of permutations of `{0, …, n−1}` (as lists) with no increasing subsequence of length
`2m+1`, and `y m r` the number of involutions of `{0, …, r−1}` with no **decreasing** subsequence of length `2m+1`.
The paper states (1) with increasing subsequences in `y` too; the two involution counts are equal by transposing
tableaux in the Robinson–Schensted correspondence (Bóna, *Combinatorics of Permutations*, 3rd ed., Theorems 7.5,
7.7 and 7.11). That equality is the one fact quoted rather than formalised.

## Paper to Lean (namespace `WilfInvolution`)

| paper | Lean |
|---|---|
| row insertion, its inverse, Schensted's theorem for the first row | `RS.ins_WF`, `RS.unins_ins`, `RS.ins_unins`, `RS.schensted` |
| Lemma 2 (nestings and decreasing subsequences) | `Enc.DS_iff`, `Enc.noDS_iff` |
| Lemma 3 (involutions ↔ closed walks of folded walkers) | `Enc.T_step`, `Enc.card_inv_eq` |
| colour splitting of a history, equation (3) | `HS_split`, `redEvents_parity` |
| Section 3 (the edges of the colourless picture) | `edge10`, `edge21`, `edge11`, `edge20`, `vert_step` |
| Lemma 4 (wall lemma) | `phi_step`, `phi_hedge`, `wall_lemma` |
| Theorem 5 (the involution) | `recolour_hist`, `recolourHist_twice`, `invol_spec`, `signed_sum` |
| Proposition 6 (unfolding) | `Fu_fixed`, `U_Fu`, `Fu_Uh`, `card_FixSet`, `count_walks` |
| Lemma 7 (local swap) | `card_DU_eq_card_UD`, `legal_swap` |
| Section 6 (sorting to `UⁿDⁿ`) | `cnt_swap`, `cnt_sorted`, `closed_walks_sorted`, `card_FixSet_eq`, `signed_sum_eq` |
| Robinson–Schensted count: walks `UⁿDⁿ` = permutations with no increasing subsequence longer than `k` | `Perms.card_fib`, `Perms.cntT_eq`, `Perms.card_perms_eq_cnt` |
| Theorem 1 (Wilf's identity) | `wilf_even` (left side as a walk count), `wilf_even_perms` (as a permutation count) |

## Mutation tests

`scripts/` holds four suites (`wilfinvolution`, `wilfunfold`, `wilfencode`, `wilfperms`; 51 mutants). Each mutant
makes one stated result or definition false, and every one is rejected by Lean while the untouched files compile.
Run them after `lake build` with `cd scripts && python3 run_mutants.py` (resumable; `--status` shows progress).
