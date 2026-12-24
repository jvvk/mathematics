# Lean formalisation: sums and differences of two positive cubes in exactly k ways

Module `LeanProofs/Taxicab.lean` (Lean v4.36.0, Mathlib `v4.36.0`). The cubic u³ + v³ = 9 is handled through its
Weierstrass model E: y² + y = x³ − 1 (Cremona 243a1) with Mathlib's group law, u = (y + 2)/x, v = (1 − y)/x and
P = (1, 0), the image of (2, 1); `W n` is the least common denominator of the coordinates of nP on the cubic.
`r N` and `rm N` count N = x³ + y³ (1 ≤ x ≤ y) and N = x³ − y³ (x > y ≥ 1).

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`axiom-validation.txt`). No `sorry`.

## Cited inputs, taken as hypotheses

| Prop | Paper | Source |
|---|---|---|
| `MordellWeil` | Lemma 1: every rational point is nP for a unique n ∈ ℤ | 243a1, LMFDB; certified by `verify/certificate.gp` |
| `EIS` | Lemma 3: W_n has a primitive prime divisor for every n > 1 | Everest, Ingram and Stevens 2009, Theorem 1.2 |
| `InfPositive` | Lemma 4: infinitely many positive indices | the paper's lemma (C(ℝ) is a circle) |
| `InfMixed` | Lemma 6: infinitely many mixed indices | the paper's lemma |

## Results

| Paper | Lean | Uses |
|---|---|---|
| The change of coordinates and its inverse; negation is the swap | `uv_onC`, `toE_eq`, `toE_uc_vc`, `uc_neg`, `Wpt_dvd_iff` | none |
| Lemma 2: r(9d³) = #{n positive : W_n ∣ d} | `count` | `MordellWeil` |
| Lemma 5: r⁻(9d³) = #{n mixed : W_n ∣ d} | `dcount` | `MordellWeil` |
| 2P, 3P, W_2 = 7, W_3 = 438 | `two_P`, `three_P`, `W_two`, `W_three` | none |
| Every index is positive or mixed | `pos_or_mixed` | none |
| Theorem 2: r(9(3^a D_k)³) = k | `explicit` (with `core`) | `MordellWeil`, `EIS`, `InfPositive` |
| Theorem 3: r⁻(9(3^a D′_k)³) = k | `diff_explicit` | `MordellWeil`, `EIS`, `InfMixed` |
| Theorem 1: for every k ≥ 0, infinitely many N with r(N) = k | `main` | `MordellWeil`, `EIS`, `InfPositive` |
| Theorem 3, second part: the same for r⁻ | `main_diff` | `MordellWeil`, `EIS`, `InfMixed` |

The case k = 0 (cubes modulo 9) is proved inside `main` and `main_diff` with no hypothesis. Not formalised: Remark 2
(r(Np³) = r(N)), which no theorem uses.

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints each statement and its
axioms. Mutation tests: `cd scripts && python3 mutate.py mutants.toml` (15 false variants, each must be rejected;
the unmutated file must compile).
