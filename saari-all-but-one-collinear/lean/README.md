# Lean formalisation of Theorem 2

**Not covered:** Theorem 1 without a crossing (Sections 6 to 9 of the paper) is proved by hand only.

Lean 4 v4.36.0 with Mathlib v4.36.0, namespace `Saari`. The statement is `Saari.AllButOneOnALine` in
`LeanProofs/Saari/Statement.lean`; it is proved as `Saari.allButOneOnALine` in `LeanProofs/Saari/AllButOne.lean`.
No `sorry`; every theorem listed in `CheckClaims.lean` depends only on `propext`, `Classical.choice` and `Quot.sound`
(`axiom-validation.txt`).

The definitions `inertia`, `newton` and `Solution` are those of truth-mines, pull request 740 (MIT licence, see
`NOTICE`), so the two results are about the same objects. A `Solution` has positive masses, an open interval of times,
centre of mass at the origin, no collisions, and satisfies Newton's equations with gravitational constant one.

| Paper | Lean |
|---|---|
| Theorem 2 (Theorem 1 with the additional assumption that all bodies are collinear at some time) | `allButOneOnALine` |
| Corollary 3 with the same additional assumption (both directions, one equivalence) | `admissible_iff`; see also `CollinearCentral.admissible`, `Admissible.rigid` |
| All bodies collinear at every time (special case) | `allOnALine` |
| Example of the introduction satisfies all assumptions | `Example.hypotheses_hold` |
| Lemma 2.1 | `pairing_position_velocity`, `speed_eq_potential`, `potential_const`, `Solution.angular_const`, `angular_sq_le`, `uniform_rotation_of_equality` |
| (3.1), derivatives of the motion on the line | `RealCrossing.force`, `RealCrossing.jerk_parts`, `RealCrossing.snap_parts` |
| (3.2), derivatives of the area | `RealCrossing.triples` |
| Lemma 3.2 | `kernel_card_le` |
| Lemma 3.3 | `RealCrossing.spin_ne_zero` |
| (3.3), (3.4), (3.7) | `RealCrossing.relation` |
| Lemma 3.4 | `card_le_four`, `rel_zero_card` |
| Proposition 3.1 | `RealCrossing.perpendicular` |
| Figure 2: four solutions can occur | `four_solutions_occur` |
| Lemma 4.1 | `four_bounds`; the printed argument for one negative solution: `one_negative_bounds` |
| Lemma 4.4 | `moment_inequality` |
| Section 4, identities and contradiction | `RealCrossing.five_contradiction` |
| Section 5, passage to imaginary time | `identity_transfer`, `identities_of_crossing` |
| (5.3) | `velocity_product`, `rpotential_const`, `spin_const` |
| Lemma 5.1 | `imag_bounds`, `global_imaginary_motion`, `exists_solution_of_apriori`, `exists_global_solution` |
| Lemma 5.2 | `height_le`, `shape_product_le` |
| (5.5) | `determinant_identity` |
| End of the proof | `no_long_motion`, `equality_of_crossing` |

One proof differs from the text: `card_le_four` uses polynomial identities instead of convexity and Rolle's theorem.
For one negative solution in Lemma 4.1 there are two proofs, the printed one (`one_negative_bounds`) and another
polynomial inequality inside `four_bounds`, which is the one the theorem uses.

`scripts/mutants.toml`: 25 altered statements (the theorem without one of its assumptions, with four bodies, or without
the rotation; wrong constants in the lemmas; a wrong mass in the example; a wrong exponent or
multiplier in the corollary). Each makes the unchanged proof fail
(`scripts/saari-mutation-run.txt`; it ran in the source project on identical files). This shows that the proofs use the
assumptions, not that every altered statement is false.

`PaperLib/` and the TauCeti dependency belong to the shared Lake project and are not used by this proof.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
