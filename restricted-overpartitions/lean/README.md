# Lean sources: Section 6 and the deduction of Theorem 1.1

Lean 4.36.0; `lake-manifest.json` pins Mathlib to v4.36.0. `SOURCE-SNAPSHOT.json` records the development commit and the SHA-256 of every source file. The vendored `PaperLib` modules come with the shared project layout and are not used here.

    lake exe cache get
    lake build LeanProofs
    lake env lean CheckClaims.lean
    cd scripts && python3 -I mutate.py mutants.toml      # optional: 10 mutants

`CheckClaims.lean` prints the statements and their axioms (`axiom-validation.txt` holds the output). Only `propext`, `Classical.choice` and `Quot.sound` are used.

**Scope.** This is not a formal proof of Theorem 1.1. It is a proof that Theorem 1.1 follows from the hypotheses listed below, for an arbitrary integer sequence `P`. Nothing in the files identifies `P` with the overpartition counts. The modular forms of Sections 2 to 4, the finite computation of Section 5, Lemma 6.1, the recurrence (6.2) and Theorem 1.2 are not formalised.

| Paper | Lean (namespace `Overpartitions`, file `LeanProofs/Overpartitions/Core.lean`) |
|---|---|
| The operator U and the module p^j L | `U`, `L e j` (the closure of a span of power series over the p-adic integers) |
| Proposition 6.2, from Proposition 5.1 | `U_block_mem` |
| Theorem 1.1, congruence (1.2), p = 13 | `congruence_gain_one` |
| Theorem 1.1, congruence (1.3), p = 7 | `congruence_gain_half` |

Both final theorems are stated for any prime p ≥ 5 for which the hypotheses hold.

| Hypothesis | What it is in the paper |
|---|---|
| `hshift` | (4.1), the shift by y |
| `hrec` | (6.2), the recurrence for U e_r |
| `hS`, `hcv`, `hc1` | Lemma 6.1, the symmetric functions as polynomials in y with divisible coefficients |
| `hbase1`, `hbase` | Proposition 5.1, that is (5.1) for r ≤ p |
| `hA` (for 13), `hA2` (for 7) | A ≡ 0, respectively A² ≡ 0, modulo p |
| `hstart`, `hstart1` | Proposition 5.2: f lies in p L |
| `hstart2` (for 7) | U f lies in 7² L |

The mutation suite plants ten stronger or altered statements and confirms that Lean rejects each. It was run on development commit f190f3f; the files here differ from that commit only in comments.
