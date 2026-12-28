# Lean proof: contact tracing and the reproduction number

Lean 4.36.0 with Mathlib v4.36.0. All names are in the namespace `TestTrace`; the files are in `LeanProofs/TestTrace/`.

| Paper | Lean |
|---|---|
| The component as a sequence of independent events, equation (1) | `IsChain`, `exists_chain`, `IsChain.mean_count`, `IsChain.mean_diagnose` |
| Theorem 1, formula | `IsChain.rInd` |
| Theorem 1, monotonicity | `rInd_strictAnti_p`, `rInd_strictAnti_δ`, `rInd_strictAnti_fraction` |
| Critical tracing probability (4) | `rInd_pCrit` |
| Section 3 | `IsChain.meanJumps`, `corrected_eq`, `printedR_not_antitone` |
| The functions (9) solve the forward equations (8) | `forward_zero`, `forward_succ`, `prob_zero_right` |
| The growth rate (3) exists and is unique | `existsUnique_growthRate` |
| Euler-Lotka identity (14) | `IsGrowthRate.eulerLotka` |
| Theorem 2 | `IsGrowthRate.compare`, `IsGrowthRate.nonneg_iff` |
| Theorem 3 | `growth_phase_strictAnti`, `rStar_lt_one` |

`survive` is the function S_x(a) of the paper. It is **defined** by formulas (10) and (12), with the probabilities P_k given by (9). **Not** formalised:
the infinite series printed in 2022 (`corrected_eq` and `printedR` use the expected number of events, computed from the sequence), that averages over a surviving epidemic converge to it (Nerman's theorem), the derivation of (10) and (12) from the process, that the solution
of the forward equations is the law of the process, and the step from the epidemic to its components.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # axioms: propext, Classical.choice, Quot.sound
```

`scripts/mutants.toml` plants 18 false variants; all are rejected and the untouched files pass (output in `mutation-run.txt`):
`cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or later). `PaperLib/` is vendored by the source project and is not used by this proof.
