# Lean formalisation: primitive solutions of m d(m) = n d(n)

Module `LeanProofs/GuyB12/Main.lean` (Lean v4.36.0, Mathlib `v4.36.0`), with `d n = n.divisors.card`.

Two results are cited, not formalised, and enter only as hypotheses:

- `SymmetricPairsUnbounded`: Banks, Pollack and Pomerance, *Symmetric primes revisited*, Integers 19 (2019) A54,
  Lemma 2 (Theorem 5 of the paper), which gives arbitrarily large sets of pairwise symmetric primes; the hypothesis
  is its consequence that prime pairs p < q with gcd(p − 1, q − 1) = q − p and p arbitrarily large exist.
- `MaynardTwo`: Maynard, *Dense clusters of primes in subsets*, Compos. Math. 152 (2016), Theorem 3.4 with m = 2,
  y = x. Used only for the second, longer route, which deduces the theorem directly from Maynard's theorem along the
  proof of Banks, Pollack and Pomerance, with two primes.

    theorem infinite_primP1_of_symmetric (hS : SymmetricPairsUnbounded) : {mn : ℕ × ℕ | PrimP1 mn.1 mn.2}.Infinite
    theorem infinite_primP2_of_symmetric (hS : SymmetricPairsUnbounded) : {mn : ℕ × ℕ | PrimP2 mn.1 mn.2}.Infinite
    theorem infinite_primP1 (hM : MaynardTwo) : {mn : ℕ × ℕ | PrimP1 mn.1 mn.2}.Infinite
    theorem infinite_primP2 (hM : MaynardTwo) : {mn : ℕ × ℕ | PrimP2 mn.1 mn.2}.Infinite

| Paper (`paper/n-times-divisor-count.tex`) | Lean |
|---|---|
| Definition 1 (Guy's and Schott's primitivity) | `IsSol`, `PrimP1`, `PrimP2`, `PrimP1.toP2` |
| multiplicativity of d | `d_formula`, `d_mul_coprime` |
| Lemma 3 (classification of prime ratios), both directions | `classify`, `classify_converse` |
| Proposition 4: a solution of ratio p/q exists iff q − p divides p − 1 | `ratio_exists_iff` |
| Proposition 4: the solutions of ratio p/q are exactly (um, un), u coprime to pq | `sol_shape`, `mul_sol`, `dvd_of_sol` |
| Proposition 4: (m, n) is a solution, primitive in Guy's sense | `explicit_sol`, `explicit_primitive` |
| Proposition 4: the only primitive one, in Schott's sense | `unique_primitive` |
| Theorem 5 (Banks, Pollack and Pomerance), cited | `SymmetricPairsUnbounded` (hypothesis) |
| Theorem 2 (main theorem) | `infinite_primP1_of_symmetric`, `infinite_primP2_of_symmetric` |
| Heath-Brown's sets, in the proof of Theorem 5 (lcm induction as in USAMO 1998 B2) | `coeffSet`, `coeffSet_prop` |
| Theorem 2 from Maynard's theorem (the proof of Theorem 5, two primes) | `Admissible`, `MaynardTwo` (hypothesis), `infinite_primP1`, `infinite_primP2` |

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints the statement and the axioms
of thirteen theorems: `classify`, `classify_converse`, `sol_shape`, `mul_sol`, `ratio_exists_iff`, `dvd_of_sol`,
`explicit_primitive`, `unique_primitive`, `coeffSet_prop` and the four infinitude theorems. Each uses only
`propext`, `Classical.choice` and `Quot.sound` (`classify_converse` only `propext` and `Quot.sound`); the last run is
in `axiom-validation.txt`. The axiom list is printed for reading; it is not enforced by the build.

Mutation tests: `cd scripts && python3 mutate.py mutants.toml`. Sixteen planted errors in the statements (a wrong
divisor-count formula, wrong exponents, q not assumed prime, primitivity allowing g = 1, the wrong divisibility in
the equivalence, Maynard's theorem with one prime value, the wrong symmetric-pair condition, a multiplier not
coprime to q, and others), each must
be rejected, and the unmutated file must compile. A rejection is a Lean error: for some mutants it is a failed proof
step rather than a disproof. Last run: `scripts/mutation-run.txt`, 16/16 rejected.
