import ShellWalk
open Set MeasureTheory
noncomputable section
namespace Corner.Bands
lemma jump_cost (p q : Bias) (l : ℤ) {k t : ℕ} {s H : ℝ}
    (u : (k:ℤ) ≤ l ∨ l+t ≤ -(k:ℤ)) (a : 0 < k) (h : |2*s| ≤ 1) (g : s^2*t ≤ 1) :
    (law p q).real (long origin k ∩ jump l t s H) ≤
      tailProb p q k * (2 * Real.exp (8-s*H/4)) := by
  have m : MeasurableSet (jump l t s H) := (hit_meas ..).union (hit_meas ..)
  have d : depends (jump l t s H) (strip true (2*l) (2*l+2*t)) :=
    fun w v e => or_congr (hit_dep _ _ _ _ _ w v e) (hit_dep _ _ _ _ _ w v e)
  have c : Disjoint (core k) (strip true (2*l) (2*l+2*t)) := by
    apply Set.disjoint_left.mpr
    rintro i m ⟨_,r,y⟩
    change i.2.natAbs ≤ k at m; omega
  rw [disjoint_factor p q (long_meas ..) m (local_exit _) d c]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  rw [two_mul]
  apply (measureReal_union_le _ _).trans
  exact add_le_add ((hit_bound p q true (by omega) _ h _).trans
    (Real.exp_le_exp.mpr (by linarith)))
    ((hit_bound p q true (by omega) _ (s:= -s) (by rw [mul_neg,abs_neg]; exact h) _).trans
    (Real.exp_le_exp.mpr (by linarith)))
lemma overflow_step (p q : Bias) {k n : ℕ} {R H : ℝ}
    (pk : 0 < k) (u : k ≤ n) (r : 1 ≤ R) (b : (n:ℝ) = R^2) (h : 0 < H) :
    (law p q).real (overflow n H)*H ≤
      2*((law p q).real (overflow k (H/2))*(H/2)) +
      32*Real.exp 8*tailProb p q k*R := by
  let s := 1/(2*R)
  have rp : 0 < R := by linarith
  have sp : 0 < s := by unfold s; positivity
  have x : |2*s| ≤ 1 := by rw [abs_of_pos (by positivity)]; unfold s; field_simp; linarith
  have y : s^2*↑(n-k) ≤ 1 := by
    rw [Nat.cast_sub u,b]; unfold s; field_simp; nlinarith
  have m := jump_cost p q k (H:=H) (Or.inl le_rfl) pk x y
  have t := jump_cost p q (-(n:ℤ)) (H:=H) (Or.inr (by omega)) pk x y
  have w := (measureReal_mono (escape u sp H) (measure_ne_top (law p q) _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add le_rfl m)) t))
  have z : Real.exp (8-s*H/4)*H ≤ 8*Real.exp 8*R := by
    rw [Real.exp_sub,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
    have j := Real.add_one_le_exp (s*H/4)
    have f : H ≤ 8*R*Real.exp (s*H/4) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (by linarith : s*H/4 ≤ Real.exp (s*H/4))
        (by positivity : 0 ≤ 8*R))
      unfold s; field_simp; linarith
    linarith [mul_le_mul_of_nonneg_left f (Real.exp_pos 8).le]
  linarith [mul_le_mul_of_nonneg_right w h.le,
    mul_le_mul_of_nonneg_left z (show 0 ≤ tailProb p q k from measureReal_nonneg)]
#print axioms overflow_step
end Corner.Bands

