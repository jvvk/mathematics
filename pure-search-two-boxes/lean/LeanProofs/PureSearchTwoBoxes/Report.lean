import LeanProofs.PureSearchTwoBoxes.Main

/-! Axiom report: the best pure search sequence for two boxes (Bui–Lidbetter–Lin, Conjecture 21). -/

-- Lemma 2 of the paper (tail bound) and the deviation step.
#print axioms PureSearchTwoBoxes.P_ge_geom
#print axioms PureSearchTwoBoxes.run_then_switch
-- The comparison m ρ > δ.
#print axioms PureSearchTwoBoxes.δ_lt
-- Lemma 4 of the paper (budget lemma).
#print axioms PureSearchTwoBoxes.blk_of_feasible
#print axioms PureSearchTwoBoxes.feasible_shift
#print axioms PureSearchTwoBoxes.tail_unique
-- Lemma 3 of the paper (values of the tail).
#print axioms PureSearchTwoBoxes.tau_feasible
-- Theorem 1 of the paper.
#print axioms PureSearchTwoBoxes.xiStar_hasSum
#print axioms PureSearchTwoBoxes.unique_best
#print axioms PureSearchTwoBoxes.V_le
#print axioms PureSearchTwoBoxes.V_closed
