# Lean proof that Maker wins on {1, …, p²}

`LeanProofs/RadoGame/PrimeSquare.lean` defines the game: `HasSol k S` says that S contains a solution of 1/x₁ + … + 1/x_k = 1/y, and
`MakerWins n k M B` that Maker, to move, can force one on {1, …, n} when Maker owns M and Breaker owns B.

| Paper | Lean |
|---|---|
| Lemma 4, solutions with three different numbers | `hasSol_of` |
| Two forced replies, then a double threat | `forced` |
| Theorem 3, p = 43 | `makerWins_43` |
| Theorem 3, p ≡ 82 (mod 143) | `makerWins_family`, for every such p, prime or not |
| The conjecture fails for infinitely many primes | `infinite_counterexamples` |

The lower bound f(k, −1) ≥ k+1 is quoted in the paper from Gaiser and Horn and is **not** formalised.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # axioms: propext, Classical.choice, Quot.sound
```

`scripts/mutants.toml` plants nine false or unprovable variants; all are rejected and the untouched file passes:
`cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or later). `PaperLib/` is vendored by the source project and is not used by this proof.
