# lean/

Lean 4 (v4.36.0, Mathlib pinned in `lake-manifest.json`) formalisation of the algebraic identities and finite facts
of the paper. Source: `LeanProofs/HeronPrimitive.lean`; axiom report: `LeanProofs/HeronPrimitive/Report.lean`.

```
lake exe cache get && lake build && lake env lean CheckClaims.lean
```

Every statement depends only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`, or a subset);
the last isolated build is in `build-validation.log` and its axiom report in `axiom-validation.txt`.

| Paper | Lean name(s) |
|---|---|
| Section 3: b = m(m+2n), t² + tv + v² = w² | `prop1_b`, `prop1_w` |
| Proposition 1: row sums and the product of R₃ | `prop1_sum12`, `prop1_sum3`, `prop1_prod3` |
| Proposition 1: the last two entries of R₃ are (t² + v² ± (t − v)w)/2 | `prop1_R3_entries` |
| Section 5: ∏ Lᵢ = tvb | `prop1_L` |
| Example (m, n) = (2, 1): the values t, v, b, w = 3, 5, 8, 7 | `prop1_example` |
| Remark 1: the degree-eight identity, the point (4/3, 25/9), the fourth row at (4, 3) | `remark1_identity`, `remark1_point`, `remark1_example` |
| Lemma 2: sums, products, SN identity, constant, positivity on 60/19 < m/n < 50/3 | `lemma2_sum`, `lemma2_prod`, `lemma2_SN`, `lemma2_const`, `lemma2_pos` |
| Section 4 seed: coprime, interval, square condition | `seed_coprime`, `seed_interval`, `seed_square` |
| Section 4 seed: the five side gcds are 1155; the gcds at (1, 0) and (0, 1) | `seed_gcd`, `axis_gcd_10`, `axis_gcd_01` |
| Section 4 seed: perimeter P₀; 1155² divides the undivided area numerator 3379530·m₀n₀w₀ (so the divided area is an integer) | `seed_perimeter`, `seed_area_div` |
| Lemma 3: m₀/n₀ ≡ −19 and w₀ ≡ 0 modulo 31 and 71 | `seed_reduction` |
| Section 5: the two certificates' factorisations, s₀ and N₀; the primes; M > 3N₀ and M > s₀ | `cert_34_21`, `cert_33_19`, `cert_primes`, `cert_M` |
| Section 6: the model (1) and its discriminant | `model`, `disc_Ec` |

Not formalised: the distinctness of the five seed triangles and their triangle inequalities, the simple roots modulo 31 and 71, the exact row counts of Section 5 (certified by two independent programs in `../verify`), the
infinite order of the seed and the rank in Remark 1 (PARI/GP), and the proofs of Theorems 1 to 3 beyond these
facts, which use Green–Tao–Ziegler, the Mordell–Weil theorem and canonical heights.

Planted errors: `cd scripts && python3 mutate.py mutants.toml` runs 12 mutants, each a wrong version of a stated
fact; all are rejected (last run in lean-proofs-436 at commit c395542, log in `scripts/mutation-run.txt`).
