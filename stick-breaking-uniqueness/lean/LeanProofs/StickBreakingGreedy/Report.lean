import LeanProofs.StickBreakingGreedy.Main

/-! Axiom report: breaking a stick evenly, the greedy assumption is not needed. -/

-- Lemma 2 (the paper's Lemma 7): the unique longest stick is broken, and c/(n+1) < ℓₙ < c/n.
#print axioms StickBreakingGreedy.brk_len_lt_of_mem
#print axioms StickBreakingGreedy.brk_len_bounds
-- Proof of Theorem 1: every stick is broken; the index window; the counting step; the greedy tree.
#print axioms StickBreakingGreedy.exists_brk_eq
#print axioms StickBreakingGreedy.index_window
#print axioms StickBreakingGreedy.live_eq_image
#print axioms StickBreakingGreedy.children
#print axioms StickBreakingGreedy.brk_len_rec
-- The squeeze (Theorem 8 of BBF) and the conclusion.
#print axioms StickBreakingGreedy.eq_of_rec_bounds
#print axioms StickBreakingGreedy.brk_len_eq
#print axioms StickBreakingGreedy.bet_unique
-- Section 6: the ratio bound follows from the two size bounds.
#print axioms StickBreakingGreedy.ratio_lt_two
