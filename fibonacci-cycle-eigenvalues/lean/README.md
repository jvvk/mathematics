# Lean formalisation: double eigenvalues of Fibonacci-weighted cycles (partial)

Lean 4 (v4.34.0) with Mathlib, four files: `LeanProofs/FibonacciCycle.lean` (summary and import),
`FibonacciCycle/Transfer.lean` (words, transfer matrices, Lemma 3.1, Lemma 4.1), `FibonacciCycle/Main.lean`
(Lemmas 3.2, 4.2, 4.3, Theorem 1.1 in transfer form, Proposition 4.4) and `FibonacciCycle/Escape.lean` (Section 5
and the bound `n < 610`). Every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`;
`Escape.lean` prints the axioms of the headline results when it is compiled, and `CheckClaims.lean` restates them.

Coverage: **partial, at the level of transfer matrices.** The formalisation proves the statements about the
transfer matrix `M^{(n)}(λ)` from which the paper reads off its eigenvalue counts. It does not formalise the link
between `M^{(n)}(λ)` and the Laplacian, so the two theorems are proved in transfer form only:

- **Theorem 1.1, transfer form** (`double_iff`): for `k ≥ 4` and weights `a ≠ b`, both positive, in any ordered
  field, `M^{(4F_k)}(λ) = I` if and only if `tr M_{s_{k−1}}(λ) = 0`, for every `λ`.
- **Theorem 1.2, infinite part** (`lam_one_bound`): for weights `1, 2` over `ℚ`, `M^{(n)}(1) = I` implies
  `n < 610`.

Not formalised:

- Lemma 2.1 (the `λ`-eigenspace of the weighted Laplacian `L_n` is isomorphic to the fixed space of `M^{(n)}(λ)`),
  through which "`λ` is a double eigenvalue" becomes "`M^{(n)}(λ) = I`";
- Lemma 2.2 (`tr M_u(λ) = 2 cos θ` has `N` simple real roots, via the Hermitian twisted Laplacian), and hence the
  count `d(4F_k) = F_k` of Theorem 1.1 and the counts `d(F_k) = d(2F_k) = 0` of Proposition 4.4;
- the finite exact computation behind Theorem 1.2 (that for `1 ≤ n < 610`, `M^{(n)}(1) = I` exactly when
  `n ∈ {20, 33, 53, 106}`; `M^{(0)} = I` trivially), which is `../verify/lam1.py`;
- Conjecture 6.1 and the other computations of Section 6.

| Paper | Lean | File |
|---|---|---|
| The Fibonacci word `s_j`, its prefixes, transfer matrices `T`, `M_u`, `M^{(n)}`, traces `x_j` | `s`, `pre`, `T`, `Mw`, `Mn`, `x` | `Transfer.lean` |
| Lemma 3.1: the first `4\|U\|` letters are `U U V V` | `word_UUVV` | `Transfer.lean` |
| Lemma 3.2: the trace map `x_{j+3} = x_{j+2} x_{j+1} − x_j` for `j ≥ 0`, the commutator invariant and its value, and `x_0`, `x_1`, `x_2` computed directly (the paper's first case, through `x_{−1} = 2`, is not stated) | `trace_map`, `comm_invariant`, `comm_value`, `x_zero`, `x_one`, `x_two` | `Main.lean` |
| Lemma 4.1: `D²C² = I` iff `tr C = 0`, or `tr P = tr Q = 0`, or `C = ±I` | `three_cases` | `Transfer.lean` |
| Lemma 4.2: `M_{s_j}(λ) ≠ ±I` for `j ≥ 2` | `not_pm_one` | `Main.lean` |
| Lemma 4.3: `x_{j+1}` and `x_j` do not vanish together | `not_both_zero` | `Main.lean` |
| **Theorem 1.1**, transfer form | `double_iff` | `Main.lean` |
| Proposition 4.4, transfer form: `M^{(F_k)}(λ) ≠ I` and `M^{(2F_k)}(λ) ≠ I` | `easy` | `Main.lean` |
| Lemma 5.1: `2^{ℓ_j} M_{s_j}(1)` has integer entries, `2^{F_{j−7}} x_j(1)` is an odd integer (so `v₂(x_j(1)) = −F_{j−7}`), and no smaller power of `2` clears `M_{s_j}(1)` | `intAt_P`, `trace_odd`, `fib_le_of_intAt` | `Escape.lean` |
| Lemma 5.2, one step of the Zeckendorf factorisation | `pre_zeck` | `Escape.lean` |
| **Theorem 1.2**, infinite part: `M^{(n)}(1) = I` implies `n < 610` | `lam_one_bound` | `Escape.lean` |

Small differences from the paper: `trace_odd` is proved for `j ≥ 8` (the paper states `j ≥ 9`; `x_8 = 3/2` also
fits), and the norm induction starts at `j = 7, 8`, using `ℓ_7 = 0`, where the paper tabulates up to `j = 10`.

## Build

The mutation runner needs Python 3.11 or later (`tomllib`).

```
lake exe cache get                                  # Mathlib build cache
lake build                                          # compiles every file and prints the axiom audit
lake env lean CheckClaims.lean                      # restates each headline result and its axioms
cd scripts && python3 mutate.py mutants.toml        # twelve false variants, each rejected
```

The mutation suite (`scripts/mutants.toml`, runner `scripts/mutate.py`) compiles a mutated copy of a file for each of
twelve false statements: the prefix `U V U V`, Lemma 4.1 without its second case, the trace map with the wrong sign,
a wrong commutator value, a wrong `x_2`, `tr M_{s_j} ≠ 2` in place of `M_{s_j} ≠ ±I`, Theorem 1.1 at `3F_k`, Theorem
1.1 without `a ≠ b`, Proposition 4.4 at `4F_k`, a wrong 2-adic valuation, a norm bound too small, and `n < 106`. Every
mutant is rejected and the untouched files compile (`mutation-validation.log`).
