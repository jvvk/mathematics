import System
open Filter Finset
noncomputable section
namespace Corner
set_option maxHeartbeats 1250000
variable {w : ℕ → ℝ}

lemma first_w (h : Rec w) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)*w n ≤ K/(n:ℝ)^alpha := by
  obtain ⟨A,pa,a⟩ := coarse (first_system h)
  obtain ⟨C,pc,c⟩ := h.estimate
  refine ⟨C*33+4/15*A,by positivity,?_⟩
  filter_upwards [a,c,eventually_gt_atTop 0] with n an cn hn
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q : (0:ℝ) < n := by linarith
  have t : massSum w n ≤ A/(n:ℝ)^alpha := (le_abs_self _).trans an
  have u : defect w n ≤ C*33 := by
    refine (le_abs_self _).trans (cn.trans (mul_le_mul_of_nonneg_left ?_ pc.le))
    linarith [budget_bound h n hn,(running_bound h n).2.2]
  have a1 := alpha_bounds.2
  have e : (n:ℝ)^alpha ≤ n := (Real.rpow_le_rpow_of_exponent_le p (by linarith : alpha ≤ 1)).trans_eq (Real.rpow_one _)
  have k := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ C*33) (by positivity) e
  rw [add_div,mul_div_assoc (4/15)]
  apply le_trans (b := C*33/(n:ℝ) + 4/15*massSum w n)
  · rw [←sub_le_iff_le_add,le_div_iff₀ q]
    unfold defect at u; linarith
  · gcongr

lemma budget_decay (h : Rec w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, budget w n/n ≤ C/(n:ℝ)^alpha := by
  obtain ⟨K,hk,b⟩ := first_w h
  obtain ⟨m,hm⟩ := eventually_atTop.1 (b.and (eventually_ge_atTop 2))
  have lo := alpha_bounds.1
  have up := alpha_bounds.2
  let C := |budget w m|+2*K
  have c0 : 0 < C := by unfold C; positivity
  have c2 : 2*K ≤ C := le_add_of_nonneg_left (abs_nonneg _)
  have h2 (i : ℕ) (hi : m ≤ i) : 2 ≤ (i:ℝ) := by exact_mod_cast (hm _ hi).2
  refine ⟨C,c0,eventually_atTop.2 ⟨m,?_⟩⟩
  intro n hn
  have aux : budget w n ≤ C*((n:ℝ)-1)^(1-alpha) := by
    induction n,hn using Nat.le_induction with
    | base =>
      have t := h2 m le_rfl
      exact (le_abs_self _).trans ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2*K)).trans
        (le_mul_of_one_le_right c0.le (Real.one_le_rpow (by linarith) (by linarith))))
    | succ n hn ih =>
      have hN := h2 n hn
      have hp : 0 < (n:ℝ) := by linarith
      have q := lowerRatio hN (by linarith : 0 ≤ 1-alpha) (by linarith)
      have u : K/(n:ℝ)^alpha ≤ C*(n:ℝ)^(1-alpha)*((1-alpha)/n) := by
        rw [Real.rpow_sub hp,Real.rpow_one]
        field_simp; nlinarith
      rw [Nat.cast_succ,add_sub_cancel_right]
      have e : budget w (n+1) = budget w n + n*w n := by
        simp [budget,sum_range_succ,add_assoc]
      rw [e]
      have v := (hm n hn).1
      linarith [mul_le_mul_of_nonneg_left q c0.le]
  have hN := h2 n hn
  have hp : 0 < (n:ℝ) := by linarith
  rw [div_le_iff₀ hp]
  refine aux.trans ?_
  have le := Real.rpow_le_rpow (by linarith : 0 ≤ (n:ℝ)-1) (by linarith : (n:ℝ)-1 ≤ n)
    (by linarith : 0 ≤ 1-alpha)
  refine (mul_le_mul_of_nonneg_left le c0.le).trans ?_
  rw [Real.rpow_sub hp,Real.rpow_one]
  field_simp; norm_num
lemma second_system (h : Rec w) :
    Syst (running w) (fun n => 1/(n:ℝ)^alpha) := by
  obtain ⟨C,hp,B⟩ := h.estimate
  obtain ⟨A,pa,a⟩ := coarse (first_system h)
  obtain ⟨D,pd,d⟩ := budget_decay h
  refine ⟨C*(A+D)+30*A,by positivity,?_⟩
  filter_upwards [B,a,d,eventually_gt_atTop 0] with n hn an dn hn0
  have t : massSum w n ≤ A/(n:ℝ)^alpha := (le_abs_self _).trans an
  have u : (|defect w n|+30*massSum w n)/(n:ℝ)^2 ≤
      (C*(A+D)+30*A)*(1/(n:ℝ)^alpha)/(n:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [show (C*(A+D)+30*A)*(1/(n:ℝ)^alpha) =
        C*(A/(n:ℝ)^alpha+D/(n:ℝ)^alpha)+30*(A/(n:ℝ)^alpha) by ring]
    exact add_le_add (hn.trans (mul_le_mul_of_nonneg_left (add_le_add t dn) hp.le))
      (by gcongr)
  obtain ⟨w₀,w₁,w₂,w₃⟩ := res_bound h hn0
  exact ⟨w₀.trans u,w₁.trans u,w₂.trans u,w₃.trans u⟩

theorem recurrence_alternative (h : Rec w) :
    linearDecay (massSum w) ∨ slowLower (massSum w) :=
  dichotomy (first_system h) (second_system h) (Eventually.of_forall fun n => (running_bound h n).1)
#print axioms recurrence_alternative
end Corner

