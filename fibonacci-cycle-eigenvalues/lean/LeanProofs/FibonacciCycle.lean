import LeanProofs.FibonacciCycle.Escape

/-!
# Double eigenvalues of cycles weighted by the Fibonacci word (formalisation, partial)

Formalises `fibonacci-cycle-eigenvalues/paper/fibonacci-cycle.tex` (Jandhyala, preprint v1,
21 Nov 2026) at the level of transfer matrices. Weights `a ≠ b > 0` in any ordered field;
Section 5 over `ℚ`.

Formalised (all from the paper's own arguments):
* Lemma 3.1 `word_UUVV` (the first `4|U|` letters are `UUVV`); Lemma 5.2 one step `pre_zeck`.
* Lemma 3.2 `trace_map`, `comm_invariant`, `comm_value`, initial traces `x_zero`, `x_one`, `x_two`.
* Lemma 4.1 `three_cases` (`D²C² = I` iff `tr C = 0`, `tr P = tr Q = 0`, or `C = ±I`).
* Lemma 4.2 `not_pm_one`, Lemma 4.3 `not_both_zero`.
* Theorem 1.1, transfer-matrix form `double_iff`: `M^{(4F_k)}(λ) = I ↔ tr M_{s_{k-1}}(λ) = 0`
  (`k ≥ 4`, every `λ`). Proposition 4.4 `easy`: `M^{(F_k)}(λ) ≠ I`, `M^{(2F_k)}(λ) ≠ I`.
* Lemma 5.1 `intAt_P`, `trace_odd`, `fib_le_of_intAt`; Theorem 1.2, infinite part
  `lam_one_bound`: `M^{(n)}(1) = I → n < 610` (weights `1, 2`).

Not formalised: Lemma 2.1 (the `λ`-eigenspace of `L_n` is isomorphic to the fixed space of
`M^{(n)}(λ)`; so "double eigenvalue" is read through it), Lemma 2.2 (the `N` real simple roots of
`tr M_u = 2 cos θ`, via the Hermitian twisted Laplacian), hence the count `d(4F_k) = F_k` itself;
and the finite computation `n < 610` behind `{20, 33, 53, 106}` (done exactly in `verify/lam1.py`).
-/
