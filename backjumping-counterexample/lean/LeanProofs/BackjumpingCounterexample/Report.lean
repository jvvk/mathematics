import LeanProofs.BackjumpingCounterexample.Main

/-! Axiom report: a counterexample to Brethouwer–Fokkink Conjecture 14. -/

-- Lemma 1: a genuine distribution, complete reducibility, the forced tree, the Bayesian factors.
#print axioms BackjumpingCounterexample.μ_nonneg
#print axioms BackjumpingCounterexample.μ_sum
#print axioms BackjumpingCounterexample.pr_eq_sum
#print axioms BackjumpingCounterexample.completelyReducible
#print axioms BackjumpingCounterexample.top_split_unique
#print axioms BackjumpingCounterexample.block_split_unique
#print axioms BackjumpingCounterexample.factor_12
#print axioms BackjumpingCounterexample.factor_34
#print axioms BackjumpingCounterexample.factor_block
-- Theorem 2: the two strategies, the appendix table, and the conclusion.
#print axioms BackjumpingCounterexample.mem_orders
#print axioms BackjumpingCounterexample.q_guarantees
#print axioms BackjumpingCounterexample.hider_bound
#print axioms BackjumpingCounterexample.guarantee_le
#print axioms BackjumpingCounterexample.early_zero_lt
#print axioms BackjumpingCounterexample.backjumping_zero_early
#print axioms BackjumpingCounterexample.optimal_no_backjump
#print axioms BackjumpingCounterexample.conjecture14_counterexample
