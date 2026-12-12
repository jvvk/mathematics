# Lean proof sources

Lean 4.36.0; lake-manifest.json pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0) and
TauCeti to its v4.36.0 tag (d91980bdc2).
SOURCE-SNAPSHOT.json records the development commit and the hash of every file. Build caches are excluded.

    lake exe cache get
    lake build LeanProofs
    lake env lean CheckClaims.lean
    python3 -I scripts/mutate.py scripts/mutants.toml

The first command fetches the pinned Mathlib cache, the second compiles the proofs, the third prints the
statements and axioms of the results below, and the last runs the mutation tests (about 50 minutes). Each
mutant states one stronger, false claim (a wider band, a closed range, a margin of zero allowed, a step
count of `L - m + 1`, and so on) and the run checks that Lean reports an error inside the mutated
statement. Three untouched files must compile first. A timeout or a crash counts as a failure, not a
rejection. The run before release ended `12/12 mutants rejected, all controls pass`.

## What is formalised

The paper's proof has a topological frame (tameness of plane arcs, the Möbius change of coordinates, the
behaviour of lifts at the two poles) and an analytic and combinatorial core. The core is formalised here;
the frame is cited (Moise, Hatcher) or argued in the paper and is not.

| Paper | Lean (namespace `HappyEdge`) |
|---|---|
| The compression `φ_b` (Section 4): identity on `[b, 1 − b]`, values in `(0, 1)`, strictly increasing | `Compression.lean`: `phi`, `phi_eq_self`, `phi_mem_Ioo`, `phi_strictMono` |
| Its explicit inverse `ψ_b`, and joint continuity of `φ` and `ψ` in `(b, y)` | `Compression.lean`: `psi`, `phi_psi`, `psi_phi`, `continuous_phi`, `continuousOn_psi` |
| Lemma 3, the covering step: two paths with the same ends in a simply connected subset lift to paths with the same end, for any covering map | `Lift.lean`: `lift_end_eq_of_simplyConnected` |
| The margin `b(x) = min(1/4, dist(x, K′)/2)`: continuous, at most `1/4`, positive, and every point of `K′` in the band lies strictly inside `[b, 1 − b]` | `Lift.lean`: `margin`, `continuous_margin`, `margin_le`, `margin_pos`, `margin_band` |
| The map `F(x + iy) = π(x + iφ_{b(x)}(y))`: equal to `π` where `b ≤ y ≤ 1 − b`, modulus `e^x`, injective, never on the slit `[0, ∞)` | `Lift.lean`: `cover`, `squeeze`, `squeeze_eq_cover`, `norm_squeeze`, `norm_cover`, `squeeze_injective`, `squeeze_not_ray` |
| Lemma 4(3),(4): common points and equal curves pull back through an injective `F` | `Lift.lean`: `common_point_pullback`, `compressed_eq_imp` |
| The new sequence `Q_i` and its length `L − m` | `Count.lean`: `newDrawing`, `newDrawing_step_e`, `newDrawing_step_other`, `card_newDrawing_steps` |

In Lean the strip is `ℂ` with `cover z = exp(Re z + 2πi Im z)`, so the band is `0 < Im z < 1` and the slit
is the non-negative real axis. `margin_band` assumes `K′` is closed, invariant under `z ↦ z − i` and
disjoint from the real axis, which is what the paper's `K′ = π⁻¹(K ∖ {0, ∞})` satisfies. The two Lemma 4
statements are one-line consequences of injectivity; they are kept so that the paper's appeal to them
has a named target. `Count.lean` works with abstract drawings `D : ℕ → ι → α` and any injective
per-edge map `N`, so it says nothing about planarity: planarity of the new drawings is Lemma 4.

Every result uses at most propext, Classical.choice and Quot.sound (axiom-validation.txt; one uses only
Quot.sound and one uses none). The folder was compiled in an isolated build without the development
cache (build-validation.log).

## PaperLib

The development project's lakefile also declares PaperLib, vendored files of google-deepmind/formal-papers
under the Apache License 2.0 (`NOTICE`, `LICENSES/`), and the TauCeti package they need. Nothing in
`LeanProofs/HappyEdge/` imports them; they are shipped unchanged so that the lakefile is the one that was
validated, and `lake build LeanProofs` does not compile them.
