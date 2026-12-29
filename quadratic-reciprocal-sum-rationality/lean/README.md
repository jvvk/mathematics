# Lean formalisation: when is the sum of 1/(an² + bn + c) rational?

Lean 4.36 with Mathlib. Every headline is a `def …Statement : Prop` in
`LeanProofs/QuadraticReciprocalSums/Challenge.lean` (which imports only Mathlib), proved as `…Statement_holds` in
`LeanProofs/QuadraticReciprocalSums.lean`. Only the standard axioms are used (`axiom-validation.txt`); there is no
`sorry`, no `native_decide` and no new axiom. Cited theorems are explicit `Prop` hypotheses:

| Hypothesis | Content | Used for |
|---|---|---|
| `SchanuelStatement` | verbatim copy of `OAI.NumberTheory.Transcendence.schanuel` (OpenAI, December 2026) | (e) |
| `NesterenkoStatement` | π and e^{π√m} algebraically independent for every integer m ≥ 1 | (c) |
| `LindemannStatement` | π is transcendental | (d) |
| `ASSTStatement` | Σ_{j≥0} A/((qj+s₁)(qj+s₂)) is transcendental iff s₁ ≢ s₂ (mod q), for positive integers and rational A ≠ 0 | (b) |

In Lean, `S = ∑' n : ℕ, 1 / (a n² + b n + c)` starts at n = 0; the question's sum is the Lean sum for
(a, 2a + b, a + b + c), with the same discriminant and the same divisibility a ∣ b.

| Paper | Lean statement | Proof |
|---|---|---|
| Theorem 1(a): D = k²a² gives S rational (explicit value `telescoping_eq`) | `TelescopingStatement` | `telescopingStatement_holds` |
| Lemma 1: bilateral sum | `BilateralStatement` (general form `bilateral`) | `bilateralStatement_holds` |
| Exponential form (3) | `B_eq_exp` | |
| π and e^{2πid} independent (from Schanuel) | `IndependenceStatement` | `independenceStatement_holds` |
| B_d(u) transcendental | `BilateralTranscendentalStatement` | `bilateralTranscendentalStatement_holds` |
| Theorem 1(e): D > 0 nonsquare, a ∣ b | `HeadlineAStatement` | `headlineAStatement_holds` |
| Theorem 1(c): D < 0, a ∣ b | `HeadlineBStatement` | `headlineBStatement_holds` |
| Theorem 1(d): D = 0, a ∣ b | `HeadlineCStatement` | `headlineCStatement_holds` |
| Theorem 1(b): D a positive square, D ≠ k²a² | `SquareStatement` | `squareStatement_holds` |

`CheckClaims.lean` prints the axioms of each. A Lean proof of the criterion in `ASSTStatement`, in a more general
form, is `deg2_transcendental_iff` in Google DeepMind's formalisation of Yuan–Li (arXiv:0909.2387).

## Mutation tests

Run from `scripts/` with `python3 mutate.py mutants.toml` and `python3 mutate.py mutants-contract.toml`. Each mutant
plants one false (stronger) statement and must fail to compile: `mutants.toml` has 14 (wrong constants, swapped
cotangents, a square discriminant allowed in (e), D < 2 in (c), ...), `mutants-contract.toml` has 4 on the statements
themselves. All 18 are rejected and every control passes (`mutation-run.txt`, `mutation-run-contract.txt`).

## Build

```
lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```
