# Lean proof: a group of two-valued matrices that needs more letters than rows

| Paper | Lean | Axioms |
|---|---|---|
| Theorem 1 | `TwoValued.exists_group_degree_96` | standard |
| The answer to the question is no | `TwoValued.not_forall_embeds` | standard |
| Theorem 2, primes | `TwoValued.embeds_of_prime` | standard |
| Theorem 2, 2 ≤ n ≤ 8 | `TwoValued.embeds_of_le_eight` | standard |
| Flor's theorem for two non-negative values | `TwoValued.embeds_of_nonneg` | standard |

The standard axioms are propext, Classical.choice and Quot.sound. `IsTwoValued φ a b` says that `φ` is an injective map from the group `G` to
real `n × n` matrices that respects multiplication and takes only the values `a` and `b`. It does not ask that `φ 1` is the identity matrix.
`EmbedsInSym G n` says that there is an injective homomorphism from `G` to the permutations of `Fin n`. No result from the literature is assumed.

## Paper to Lean

| Paper | Lean, in `LeanProofs/TwoValued/` |
|---|---|
| Section 2, the 96 vectors, the group K, Lemma 3 | `Counter/Model.lean`: `R`, `K`, `hM_mul`, `cM_hM`, `sM_hM`, `cM3`, `sM3` |
| Lemma 4 | `Counter/Degree.lean`: `isotropic`, `orbit_ge`, `keeps_orbit`, `keeps_L`, `exists_plane`, `fixed` |
| Section 4, conditions (a) and (b) | `Counterexample.lean`: `pair_int`, `UZ_mem`, `VU_int` |
| Lemma 5 | `Arith.lean`: `exists_data`, `trace_le` |
| Lemma 6 | `Arith.lean`: `row_const`, `coprime`; `Bits.lean`: `embeds_of_coprime` |
| n = 6 | `Cases.lean`: `six`, with `Cube.lean`, `ColTwo.lean`, `Grid.lean` and `Cross.lean` |
| n = 8 | `Cases.lean`: `eight`, with the same files; `Sym.lean`: `eight_sym`, with `Five.lean` and `SignVec.lean` |

The example with 10 rows and 12 columns in the last remark of Section 5 is not formalised. It is recomputed in `../verify/paper_numbers.py`.
The finite checks in Section 4 and a few on the 16 points of `X` run in the Lean kernel (`decide +kernel`), not as compiled code.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # prints the axioms of every theorem in the first table
```

`scripts/mutants.toml` plants 13 false or broken variants in the proof of Theorem 2, and `scripts/mutants-counter.toml` plants 15 in the proof of
Theorem 1. All are rejected, and the untouched files pass:

```
cd scripts && python3 mutate.py mutants.toml && python3 mutate.py mutants-counter.toml      # Python 3.11 or later
```

`PaperLib/` is vendored by the source project and is not used by this proof.
