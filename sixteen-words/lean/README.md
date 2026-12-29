# Lean proof: the exact growth rate of binary subsequence covers

Lake project pinned to Lean 4.36.0 and Mathlib v4.36.0. Build:

```
lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

`CheckClaims.lean` prints each main statement and its axioms; every one depends only on `propext`, `Classical.choice`
and `Quot.sound` (`axiom-validation.txt`). `build-validation.log` records an isolated build of this folder.

## Results and Lean names

`H n b` is the least number of binary words of length `n - b` such that every binary word of length `n` contains one of
them as a subsequence (`List.Sublist`), defined in `LeanProofs/DeletionCover.lean` as in version 1.

| Paper | Lean | File |
|---|---|---|
| Theorem 1, lower bound: `g(r) ≤ H(n, n-m)` for `r ∈ [0,1]` | `DeletionCover.H_lower` (needs only `m ≤ n`) | `DeletionRate/Lower.lean` |
| Lemma 5 (count of supersequences, weighted) | `cnt_mul_le` | `DeletionRate/Lower.lean` |
| Theorem 1, upper bound: `H(n, n-m) ≤ 8mn²(n+1)M + 1` | `DeletionCover.Rate.H_upper` | `DeletionRate/Upper.lean` |
| Lemma 6 (splice) | `realise` | `DeletionRate/Chain.lean` |
| Lemma 7 (crossing) | `exists_splice` | `DeletionRate/Chain.lean` |
| Lemma 8 (fibre identity) | `sum_splice` (from the general `sum_pushforward`) | `DeletionRate/Chain.lean` |
| Lemma 9 (choice of `r`, `ν_r(L = m) ≥ 1/(8n²)`) | `exists_good_r`, with `Fv_zero`, `Fv_one`, `Fv_le`, `Fv_mul_le` | `DeletionRate/Chain.lean` |
| Lemma 10 (configurations to words) | `Gv_le`, with `path_eq_of_ell`, `tsw_ell`, `cyl_mass` | `DeletionRate/Words.lean` |
| The distribution `μ` and (1) | `sum_mu`, `mu_ge` | `DeletionRate/Words.lean` |
| Corollary 2 | `H3_lower`, `H3_upper` (every `k ≥ 0`), `cubic_le` | `DeletionRate.lean` |
| Corollary 2, `α = 2^(5/3)/3` | `lim_eq`, `alpha_eq`, `rate_tendsto`, `rate_root` | `DeletionRate.lean` |
| Blocks, submultiplicativity, Fekete (version 1) | `covers_append`, `H_mul`, `rate_exists`, `alpha_le`, `rate_16`, `rate_17` | `DeletionCover.lean` |

`alpha_eq` states `Real.exp (subadditive_log.lim / 3) = 2 ^ ((5 : ℝ) / 3) / 3`, where `subadditive_log.lim` is the
Fekete limit of `log H(3k, k) / k`; `rate_root` states `H(3k,k)^(1/(3k)) → 2^(5/3)/3`.

Not in Lean: Corollary 3 (other deleted fractions, a calculus remark on top of Theorem 1) and Theorem 4
(`15 ≤ H(15,5) ≤ 16`), which rests on the finite computations in `../verify/`.

## Mutation tests

`scripts/mutants.toml` plants 13 wrong variants (for example `32/27` replaced by `31/27` or `33/27`, an off-by-one in
the splice, the reset probability allowed to be `0` in the fibre identity, the distribution `μ` summing to `1/2`);
`cd scripts && python3 mutate.py mutants.toml` runs them, and each must be rejected. Twelve are false statements; the
thirteenth (the constant `8` replaced by `1` in `H_upper`) is rejected because the proof no longer goes through, not
because it has been shown false.

`scripts/mutants.py` is the version 1 suite for `DeletionCover.lean` (unchanged since version 1): nine wrong variants,
all rejected (`python3 scripts/mutants.py`).

The vendored `PaperLib` folder, `LICENSES` and `NOTICE` come with the Lean project (Apache-2.0 modules of
google-deepmind/formal-papers); this proof does not import them.
