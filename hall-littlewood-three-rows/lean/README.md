# Lean proof sources (Section 7: Lemma 7.4, Theorem 7.2, Corollary 7.3)

Lean 4.36.0; lake-manifest.json pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0). The
vendored PaperLib modules and the TauCeti dependency come with the shared project layout; these proofs do
not use them. SOURCE-SNAPSHOT.json records the development commit and the SHA-256 of every Lean source, the
lakefile, the manifest and the mutation scripts. Build caches are excluded.

    lake exe cache get
    lake build LeanProofs
    lake env lean CheckClaims.lean
    cd scripts && python3 mutate.py mutants.toml && python3 mutate.py defs_mutants.toml

The first command fetches the pinned Mathlib cache, the second compiles the proofs, the third prints the
statements and axioms of the three results, and the last runs the mutation tests. The statement mutants
plant one false statement each in a copy of the file; the definition mutants change `Defs.lean` in place,
restore it afterwards, and need a final `lake build` to refresh the compiled files.

**Scope.** Lean covers Lemma 7.4, Theorem 7.2 and Corollary 7.3 with every step proved; nothing is
assumed or cited. The rest of Section 7 is not formalised here: Theorem 7.1 (unimodality for hooks),
the hook formula (Proposition 7.5), the bounds of Proposition 7.7 and its finite part (checked exactly by
`verify/unimodal_v3/`).

| Paper | Lean (namespace `HLUnimodal`, file `Report.lean`) |
|---|---|
| Lemma 7.4: for an integer `m ≥ 1` and `0 < γ ≤ (m+1)/2`, `(1 + t + γt²)^m` is log-concave | `trinomial_logConcave` |
| Theorem 7.2: `W ≠ 0` with nonnegative coefficients and all complex roots of modulus 1; then `W(1+t)` has positive coefficients in degrees `0, …, deg W` and is log-concave | `circle_logConcave` |
| Corollary 7.3: for `k ≤ N`, `[N, k]_q` is log-concave at `q = 1 + t` | `gauss_logConcave` |

**Definitions** (`Defs.lean`). `LogConcave p` is the paper's notion: nonnegative coefficients, extended
by zeros, with `c_r² ≥ c_{r−1} c_{r+1}` at every index. The proofs work with the inequalities alone
(`LCIneq`), and `Report.lean` adds nonnegativity. `gauss n k` is the Gaussian polynomial, defined by the
q-Pascal rule; `Gauss.lean` pins it with Example 7.6 (`[4, 2] = 1 + q + 2q² + q³ + q⁴`) and proves
`[N, k] ∏_{i<k} (1 − q^{i+1}) = ∏_{i<k} (1 − q^{N−i})`. `Report.lean` also checks that `1 − t + t²`
satisfies the inequalities but is not `LogConcave`, so the definition cannot lose its nonnegativity
unnoticed.

**How the proofs go, and where they differ from the paper.**

- Lemma 7.4 (`TrinomialStep.lean`, `Trinomial.lean`) takes a shorter route than the paper's count of
  two-row arrays. The coefficients `A_r` satisfy `(r+1)A_{r+1} = (m−r)A_r + γ(2m−r+1)A_{r−1}`, read off
  `p·(p^m)' = m p' p^m`. For `1 ≤ r ≤ m` the ratio `A_r/A_{r−1}` is caught between the positive roots of
  two quadratics, the lower bound being log-concavity at `r`; the bound on `γ` enters at `r = 1` and in the
  inductive step. The symmetry `A_{2m−r} = γ^{m−r} A_r` gives the other half.
- Theorem 7.2 follows the paper. `Factor.lean`: `W = c (q+1)^a ∏ (q² − 2x q + 1)` with `−1 < x < 1`.
  `Newton.lean`: Newton's inequalities for nonnegative reals, proved by induction on the number of
  variables (not cited). `Expansion.lean`, `CoeffMoments.lean`: `W(1+t) = W(1) Σ_j E_j t^{2j} (1+t/2)^{D−2j}`
  and the moment form of log-concavity. `Moments.lean`: the comparison of first and second moments (the
  case `w(j) = −j²` of Yu's lemma, proved). `Linear.lean`: multiplying by `1 + ct` keeps log-concavity,
  the only case of property (P1) the proof needs. `Core.lean` and `Circle.lean` assemble the argument
  (choice of `v` by the intermediate value theorem, the bound `8E_1 ≤ D(D−1)`).
- Corollary 7.3 (`Gauss.lean`): the product identity puts every root of `[N, k]` on the unit circle.

Every result uses only propext, Classical.choice and Quot.sound (axiom-validation.txt). The folder was
compiled in an isolated build without the development cache (build-validation.log).

**Mutation tests.** `scripts/mutants.toml`: 11 false statements, each rejected (for example
`γ ≤ (m+1)/2 + 1/100`, `γ > −1`, positivity in degree `deg W + 1`, `W` itself log-concave, nonnegative
coefficients dropped, `[N, k]` itself log-concave, a weaker bound on `E_1`, the factorisation with
`−1 < x < 0`, a strict second-moment inequality). `scripts/defs_mutants.toml`: 4 changes to the
definitions (strict inequality, positive instead of nonnegative coefficients, nonnegativity dropped,
q-Pascal with `q^(k+2)`), each rejected. In both suites every unmutated control compiles.
