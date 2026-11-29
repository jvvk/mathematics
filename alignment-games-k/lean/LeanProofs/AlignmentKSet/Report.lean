import LeanProofs.AlignmentKSet.Main

/-! Axiom report: the alignment game with both players choosing `k` locations (Gerum–Lidbetter,
Section 5.2). -/

-- Step 1: only marginals matter; every hypersimplex point is a marginal vector.
#print axioms AlignmentKSet.mixed_vs_pure
#print axioms AlignmentKSet.exists_mixed
-- Certificate (complementary slackness).
#print axioms AlignmentKSet.certificate
-- Part (b): the two-level strategies are optimal; the value.
#print axioms AlignmentKSet.levels_optimal
#print axioms AlignmentKSet.value_eq
#print axioms AlignmentKSet.optimal_of_levels
-- Part (a): the levels exist (saddle point of Ψ via Sion's theorem).
#print axioms AlignmentKSet.exists_levels
-- Main theorem, and k ≥ n/2 by complementation.
#print axioms AlignmentKSet.solution
#print axioms AlignmentKSet.solution_compl
