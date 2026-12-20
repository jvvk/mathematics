# Lean formalisation

Lean 4 (toolchain `leanprover/lean4:v4.34.0`, Mathlib pinned in `lake-manifest.json`). The project is a flat set of files compiled in order by `verify.sh`; no `sorry`, no added axiom, no `native_decide` (the finite bounds in `Finite.lean` use `decide +kernel`).

| result | Lean | file |
|---|---|---|
| every antichain of ordered partitions of [n] has at most max_b b! S(n,b) elements | `OMA.S_mo_515645.main` | `Sperner.lean` |
| a largest antichain has exactly the size of a largest level | `OMA.S_mo_515645.width` | `Width.lean` |
| between adjacent levels, an injection along covers in one direction | `OMA.S_mo_515645.matching` | `Width.lean` |

`CheckClaims.lean` prints the axioms of the three: each depends only on `propext`, `Classical.choice` and `Quot.sound` (`axiom-validation.txt`). The proof guide is in the folder README. `Transport.lean` adapts the open-math-agents statement and reduction (Apache 2.0, `LICENSE-OMA`).

## Mutation tests

`scripts/mutants.toml`: 4 mutants, each a false claim (the antichain bound minus one; the level index restricted to k ≤ n − 1; a largest antichain one larger than a level; injections in both directions between adjacent levels). All are rejected while the untouched files compile (`mutation-validation.log`). Run after `sh verify.sh`: `cd scripts && python3 mutate.py mutants.toml`.
