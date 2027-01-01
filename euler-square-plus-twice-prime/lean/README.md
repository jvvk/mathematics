# Lean proof sources

Lean 4.36.0; Mathlib is pinned by lake-manifest.json (v4.36.0).
SOURCE-SNAPSHOT.json records the development commit and the hash of every file. Build caches are excluded.

    lake exe cache get
    lake build LeanProofs
    lake env lean CheckClaims.lean
    cd scripts && python3 mutate.py mutants.toml

The first command fetches the pinned Mathlib cache, the second compiles the proofs, the third prints the
statements and axioms of the results below, and the last runs the mutation tests: each plants one false
statement or hypothesis and checks that Lean rejects the file (about 30 minutes).

**What is proved.** The file formalises the logical skeleton of Theorem 4 (every N ≡ 3 mod 8 with N ≥ 11 is
a² + 2m with a odd and Ω(m) ≤ 4), as described in Section 10.9 of the paper. The main theorem `euler_four` is a
conditional implication with three hypotheses, each certified outside Lean:

- `DirectCheck`: the statement for 11 ≤ N ≤ 1.3·10¹⁰, verified by the program `verify/r5ap/three.c`;
- a `MiddleCertificate` for each N in each of the 347 blocks q^i ≤ X ≤ q^(i+20) (q = 101/100), whose numbers
  come from `verify/r5ap/prior.py`;
- a `LargeCertificate` for each N with log X ≥ 79.75, the smooth weighted inequality proved in Sections 10.4-10.8
  with `prep.py`, `large.cpp` and Dudek-Johnston, Lemma A.1.

The certificates are structures whose fields are the certified inequalities, stated in terms of Lean-defined
objects (the candidates a, m = (N - a²)/2 and its prime factorisation). The step from the numbers to Ω(m) ≤ 4 is
therefore checked by Lean; the numbers themselves, the Fourier estimate (10.3), the Poisson law, the error tables,
the interval recursion and the Mertens bounds are not formalised. The certificates are not instantiated from the
program outputs. Here X = √N / 2.

| Paper | Lean (namespace `EulerAlmostPrime`) |
|---|---|
| Theorem 4, conditional on the three certified inputs | `euler_four` |
| Section 10.2: m ≡ 1 (mod 4), N - a² even | `three_mod_eight_mod_four`, `two_mul_half` |
| Section 10.2: at most two classes k mod p with p ∣ N - (2k+1)², one if p ∣ N | `card_sq_roots_le_two`, `card_sq_roots_le_one` |
| Kuhn's identity: ∑ v(1 - log p/Λ) over p^v ∥ m equals Ω(m) - log m/Λ | `kuhn_identity` |
| Inequality (10.9) and its unweighted form in Section 10.3 | `charge_lower`, `charge_lower_mult` |
| From a positive weighted sum to one good candidate | `exists_lt_of_weighted_sum` |
| Large range: certificate to Ω(m) ≤ 4 | `LargeCertificate`, `exists_good_of_large` |
| Middle range: certificate to Ω(m) ≤ 4 | `MiddleCertificate`, `exists_good_of_middle` |
| The three ranges cover every N ≥ 11 (347 blocks, 4q²²⁰⁰ < 1.3·10¹⁰, e⁸⁰ < q⁸⁰⁴⁰) | `block_cover`, `small_to_middle`, `middle_to_large` |

All fourteen results listed in CheckClaims.lean use only propext, Classical.choice and Quot.sound
(axiom-validation.txt). The folder was compiled in an isolated build without the development cache
(build-validation.log).

The mutation suite (15 mutants: Ω ≤ 3 in place of 4, one class mod p in place of two, 346 blocks, a direct check
to 1.2·10¹⁰, a middle test that is not strict, the large range without its exclusions, ...) was run in the
development tree on the same proofs, and every mutant was rejected (`scripts/euleralmostprime-mutation-run.txt`).
