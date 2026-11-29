import LeanProofs.QuizShowRatio.Main

/-! Axiom report: the quiz show bound only gets better. -/

-- The planar problem: `F` is compact, `v` is attained and 1-Lipschitz.
#print axioms QuizShowRatio.F_compact
#print axioms QuizShowRatio.v_eq
#print axioms QuizShowRatio.v_lipschitz
-- Lemma 3 of the paper: Theorem 4's bound is the support function of `G` (largest corner line).
#print axioms QuizShowRatio.supp_le
#print axioms QuizShowRatio.kIdx_spec
#print axioms QuizShowRatio.vk_eq_line
#print axioms QuizShowRatio.vk_eq_W
#print axioms QuizShowRatio.v_le_vk
-- Lemma 4 of the paper (key lemma).
#print axioms QuizShowRatio.D_nonpos
#print axioms QuizShowRatio.key
-- Theorem 1 of the paper (the conjecture).
#print axioms QuizShowRatio.ratio_le_of_interior
#print axioms QuizShowRatio.ratio_monotone
