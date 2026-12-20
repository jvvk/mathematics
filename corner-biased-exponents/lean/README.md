# Lean proof: universal exponents for corner percolation with biased line labels

Lean 4.34.0 and Mathlib v4.34.0 (pinned in `lake-manifest.json`), 207 modules in the order listed in `verify.sh`.

- `Model.lean` defines the independent line choices, the graph, components and diameter; `Target.lean` defines the exact events, loop intensity, mean length and the statement `Result p q`.
- `Corner.full : ∀ p q : Bias, Result p q` (`Full.lean`) proves the theorem for arbitrary biases; `Corner.exponents` (`Explicit.lean`) restates it with the integrand and the radicals written out.
- The intermediate results and their roles are in [../PROOF-GUIDE.md](../PROOF-GUIDE.md); `OccupiedLaw.lean` and `IntensityLaw.lean` give the exact-diameter mass and the loop intensity, whose ratio is the mean-length law.

Checks:

- `python3 audit.py` rebuilds the combined source `../Corner.lean` from the modules, rejects `sorry`, `admit`, `axiom`, `native_decide` and `unsafe`, checks it in one fresh Lean process and confirms the axioms of `Corner.full` and `Corner.exponents` (`audit.txt`).
- `sh verify.sh` compiles each module separately (`build-validation.log`, from a run against the prebuilt Mathlib of the same pin, 2026-12-20).
- `scripts/mutants.toml`: 8 statement mutants, each a false claim (a wrong exponent or probability in a two-sided bound), all rejected (`mutation-validation.log`).
- `axiom-validation.txt`: the axioms of the headline results, from `scripts/CheckClaims.lean` (kept out of this folder because `audit.py` requires the `.lean` files here to be exactly the 207 modules).
