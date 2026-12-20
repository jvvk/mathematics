import FineScale
open Set MeasureTheory Filter
noncomputable section
namespace Corner
open Bands Duration
theorem rare_trace (p q : Bias) (K : ℕ) {ε : ℝ} (h : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ (law p q).real (hasTrace n K) < ε := by
  obtain ⟨B,M,v⟩ := config_exists p q
  have m : 1 ≤ M := by have := v.2.1; omega
  have t := larger v (show M ≤ M^2 by nlinarith)
  have b : 0 < eps (M^2) := by unfold eps; positivity
  have d : eps (M^2) ≤ 1 := by
    have g : (1:ℝ) ≤ (M^2:ℕ) := by exact_mod_cast (show 1 ≤ M^2 by nlinarith)
    unfold eps; rw [div_le_iff₀ (by linarith)]; linarith
  let a := (countConst K (M^2):ℝ)
  have l : Tendsto (fun j : ℕ => 2*a*(1/16:ℝ)^j) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/16:ℝ))
      (by norm_num) (by norm_num)).const_mul (2*a)
  obtain ⟨J,u⟩ := (l.eventually (gt_mem_nhds h)).exists
  obtain ⟨L,g,w⟩ := trace_windows b d K J
  obtain ⟨A,z⟩ := eventually_atTop.mp w
  intro N
  obtain ⟨n,y,k,r⟩ := tuning (L:=L) m (max A N)
  refine ⟨n,by omega,k,?_⟩
  apply lt_of_le_of_lt _ u
  apply le_trans (measureReal_mono (z n (by omega)) (measure_ne_top (law p q) _))
  apply le_trans (measureReal_biUnion_finset_le _ _)
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (tail_sum a (by unfold a; positivity) J L)
  obtain ⟨s,l,e⟩ := r j (Finset.mem_Icc.mp hj).2
  exact align_prob k l t e
theorem nonvanishing (p q : Bias) : ¬surfaceOrder (pop p q) := by
  intro g
  obtain ⟨K,v⟩ := macroscopic p q g
  obtain ⟨N,u⟩ := eventually_atTop.mp v
  have e := div_pos (mul_pos (retain_pos p) (retain_pos q)) (by norm_num : (0:ℝ)<2)
  obtain ⟨n,h,a,b⟩ := rare_trace p q K e N
  exact b.not_ge ((u n h).trans (measureReal_mono (short_trace a)))
theorem sharp_height (p q : Bias) :
    Scale (pop p q) (-(1+alpha)) (fun _ => True) :=
  height_exponent (Mesh.origin_recurrence p q) (nonvanishing p q)
#print axioms rare_trace
#print axioms nonvanishing
#print axioms sharp_height
end Corner

