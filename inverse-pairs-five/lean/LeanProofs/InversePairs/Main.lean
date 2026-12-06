import LeanProofs.InversePairs.Limit

/-!
# Inverse pairs (MSE 5146740): axiom report

Weil's bound for Kloosterman sums is not in Mathlib. Lemmas that use it take the hypothesis
`WeilBound p`; `weilBound` (Weil.lean) proves it from the vendored PaperLib modules, so `rate` and
`tendsto_five` are unconditional. Weil's bound (`weilBound`), Lemma 1 (`rect`), Lemma 2
(`stair`), the divisor bound (`divisor_bound`), Lemma 3 (`R_le`), the full-grid limit (`C_close`),
the layer-cake identity (`key_identity`), the main inequality (`main_ineq`) and Theorem 1 (`rate`,
`tendsto_five`).
-/

#print axioms InversePairs.weilBound
#print axioms InversePairs.rect
#print axioms InversePairs.stair
#print axioms InversePairs.divisor_bound
#print axioms InversePairs.R_le
#print axioms InversePairs.C_close
#print axioms InversePairs.key_identity
#print axioms InversePairs.main_ineq
#print axioms InversePairs.rate
#print axioms InversePairs.tendsto_five
