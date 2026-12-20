import BiasedRecurrence
open Filter Finset
open scoped Topology
noncomputable section
namespace Corner.Mesh
theorem biased_alternative (p q : Bias) :
    surfaceOrder (totalW p q) ∨ Scale (totalW p q) (-(1+alpha)) (fun _ => True) :=
  or_iff_not_imp_left.mpr (biased_height p q)
theorem vertex_bound (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      totalW p q n ≤ C*(n:ℝ)^(-(1+alpha)) ∧
      4 - (∑ j ∈ range n, totalW p q j) ≤ C/(n:ℝ)^alpha := by
  have r := biased_recurrence p q
  obtain ⟨K,k,l⟩ := first_w r
  obtain ⟨B,b,e⟩ := coarse (first_system r)
  refine ⟨max K B,lt_max_of_lt_left k,?_⟩
  filter_upwards [l,e,eventually_gt_atTop 0] with n hn en h
  have t : 0 < (n:ℝ) := by positivity
  constructor
  · rw [Real.rpow_neg t.le,Real.rpow_add t,Real.rpow_one,←div_eq_mul_inv,mul_comm (n:ℝ),div_mul_eq_div_div]
    apply (le_div_iff₀ t).mpr
    rw [mul_comm]
    exact hn.trans (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))
  · have u := (running_bound r n).1.1
    exact (le_abs_self _).trans (u.trans ((le_abs_self _).trans
      (en.trans (div_le_div_of_nonneg_right (le_max_right ..) (by positivity)))))
theorem total_sum (p q : Bias) : HasSum (totalW p q) 4 := by
  have r := biased_recurrence p q
  obtain ⟨C,hc,e⟩ := vertex_bound p q
  have t : Tendsto (fun n : ℕ => (n:ℝ)^alpha) atTop atTop :=
    (tendsto_rpow_atTop alpha_bounds.1).comp tendsto_natCast_atTop_atTop
  have l : Tendsto (fun n : ℕ => 4-C/(n:ℝ)^alpha) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).sub ((tendsto_const_nhds (x:=C)).div_atTop t)
  apply (hasSum_iff_tendsto_nat_of_nonneg r.pos _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
    (e.mono fun n hn => sub_le_comm.mp hn.2) (Eventually.of_forall r.bound)
#print axioms total_sum
#print axioms biased_alternative
end Corner.Mesh

