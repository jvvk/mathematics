# Lean formalisation

Lean 4 v4.36.0 with Mathlib v4.36.0. Namespace `GuyB11`, files under `LeanProofs/GuyB11/`. `A n = n * σ 1 n`.
No `sorry`; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound` for every listed theorem
(`CheckClaims.lean`, `axiom-validation.txt`).

| Paper | Lean |
|---|---|
| Lemma 2.3 (ratio bound), in the form y² ≤ 2^ω(x) x² | `Ratio.L6_ratio_sq`, `Ratio.L6_identity` |
| Lemma 5.1 (k integral, σ(x)σ(y) = σ(G)σ(L), square identity, k ≥ σ(G)+1) | `TheoremA.thmA_int`, `thmA_gcd_lcm`, `thmA_sq`, `thmA_lower` |
| Theorem 3 (no solution on two primes) | `TheoremB.A_inj_two_primes`, `TheoremB.three_le_omega` |
| Theorem 5 (i) in the form: every prime of xy has different exponents, and the larger exponents are not all on one side (the split m = p^a q^b, n = s^c is inferred from these, not stated); (iii) first part, (iv); (ii) in the weaker form k < 2σ(G) | `ThreePrime.three_prime_exponents_differ`, `exists_larger`, `sigma_dvd_k`, `gcd_not_power_of_lone_prime`, `k_lt_two_sigma` |
| Corollary 5.2 | `ThreePrime.cor72` |
| Proposition 5.3 and the Mersenne family | `Mersenne.L1_converse`, `Mersenne.mersenne_sol`, `Mersenne.mersenne_primitive` |
| Theorem 4 | `TheoremI.L24_mersenne` (with `thmI_struct`, `L23`, `thmI_exception`) |
| Remark 5.4 (c+1 < 4γ; c+1 < 2γ when m ∣ b or u ∣ α; Mersenne under divisibility conditions; valuation restriction) | `ResultOne.L26`, `ResultTwo.L27`, `L27_gamma_one`, `ResultThree.L28`, `ResultFour.L29` |
| Also formalised, not in the paper | `Ratio` (reduction to primitive pairs, examples), `TopPrime` (top-prime lemma), `TheoremA` extras |

Not formalised: Theorems 1 and 2, Propositions 2.2 and 3.2 (Sections 3 and 4). Theorem 5 (ii) with the sharp
constant √15/2, (iii) second part and (v). L29's clause q ∤ w²−1 rests on a finite computation and is not stated.

`scripts/mutants.toml`: 47 mutants, each a variant of one statement intended to be false (a constant, an inequality,
a dropped hypothesis). The observed outcome for each is that the file no longer compiles; that alone does not show
the variant is false, and the error can arise elsewhere in elaboration (each log line records the first error). Run logs: `scripts/guyb11-mutation-run*.txt` (21 + 8 + 7 + 5 + 6, all
rejected, each with its first error). These ran in lean-proofs-436 on files byte-identical to these, with the same
relative layout (`cwd = ".."`). Coverage: every paper row of the table above has at least one mutant; not every Lean name in it does
(for example `thmA_gcd_lcm`). One mutant (`3P: three primes bound with 3`) fails on an unbound
name rather than on the changed claim, so it is a weak test.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
