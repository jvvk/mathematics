import Decay
noncomputable section
namespace Corner
open Filter
set_option maxHeartbeats 1500000

def FasterError (x : ℕ → ℝ) (r : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, |modeError x r n| ≤ K / (n:ℝ)^alpha / (n:ℝ)^2

def slowLower (x : ℕ → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / (n:ℝ)^alpha ≤ |x n|

lemma slow_alternative {x : ℕ → ℝ} (h : Approx x alpha) :
    linearDecay x ∨ slowLower x := by
  obtain ⟨K,hp,B⟩ := h
  by_cases e : ∀ᶠ n : ℕ in atTop, |x n| ≤ 4*K/n
  · exact Or.inl ⟨4*K,by positivity,e⟩
  right
  obtain ⟨N,hN⟩ := eventually_atTop.1 (B.and (eventually_ge_atTop 5))
  obtain ⟨m,hm,hx⟩ : ∃ m : ℕ, N ≤ m ∧ 4*K/m < |x m| := by
    by_contra! t
    exact e (eventually_atTop.2 ⟨N,t⟩)
  have lo := alpha_bounds.1
  have up := alpha_bounds.2.le
  let c := ((m:ℝ)-1)^alpha*(|x m|-4*K/m)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by
    have t : 5 ≤ (m:ℝ) := by exact_mod_cast (hN m hm).2
    linarith) _) (sub_pos.mpr hx)
  refine ⟨c,hc,eventually_atTop.2 ⟨m,?_⟩⟩
  intro n hn
  have big (j : ℕ) (hj : m ≤ j) : 5 ≤ (j:ℝ) := by exact_mod_cast (hN j (hm.trans hj)).2
  have aux : c ≤ ((n:ℝ)-1)^alpha*(|x n|-4*K/n) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hn5 := big n hn
      have hn0 : 0 < (n:ℝ) := by linarith
      have t : 0 ≤ 1-alpha/n :=
        sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))
      have z := abs_sub_abs_le_abs_sub ((1-alpha/n)*x n) (x (n+1))
      rw [abs_sub_comm,abs_mul,abs_of_nonneg t] at z
      have err := z.trans (hN n (hm.trans hn)).1
      have k : (1-alpha/n)*(|x n|-4*K/n) ≤ |x (n+1)|-4*K/((n:ℝ)+1) := by
        linarith [barrier (by linarith : 4 ≤ (n:ℝ)) up hp]
      have a : 0 ≤ |x n|-4*K/n := by
        by_contra! l
        exact (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith : 0 < (n:ℝ)-1) alpha) l).not_ge
          (hc.le.trans ih)
      rw [Nat.cast_succ,add_sub_cancel_right]
      refine ih.trans ((mul_le_mul_of_nonneg_right (lowerRatio (by linarith : 2 ≤ (n:ℝ))
        lo.le (by linarith)) a).trans ?_)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left k (by positivity)
  have hn5 := big n hn
  have hn0 : 0 < (n:ℝ) := by linarith
  rw [div_le_iff₀ (by positivity),mul_comm]
  refine aux.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (Real.rpow_nonneg (by linarith : 0 ≤ (n:ℝ)-1) _)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by linarith) (by linarith) lo.le) (abs_nonneg _)

lemma fast_bound {x : ℕ → ℝ} {r : ℝ} (h : FasterError x r) (hl : 1 ≤ r) (hu : r ≤ 5) :
    linearDecay x := by
  obtain ⟨K,hp,B⟩ := h
  obtain ⟨m,hm⟩ := eventually_atTop.1 (B.and (eventually_ge_atTop 5))
  have lo := alpha_bounds.1
  have up := alpha_bounds.2.le
  have big (j : ℕ) (hj : m ≤ j) : 5 ≤ (j:ℝ) := by exact_mod_cast (hm j hj).2
  let D := 2*K/alpha
  have Dp : 0 < D := by unfold D; positivity
  let C := ((m:ℝ)-1)*|x m|+D/(m:ℝ)^alpha
  have cp : 0 < C := by
    have := big m le_rfl
    have t : (1:ℝ) < m := by linarith
    have t' : (0:ℝ) < m := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.le) (abs_nonneg _)) (by positivity)
  refine ⟨2*C,by positivity,eventually_atTop.2 ⟨m,?_⟩⟩
  intro n hn
  have aux : ((n:ℝ)-1)*|x n|+D/(n:ℝ)^alpha ≤ C := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h5 := big n hn
      have h0 : 0 < (n:ℝ) := by linarith
      have t := abs_step h5 hu (hm n hn).1
      have k : (n:ℝ)*|x (n+1)| ≤ ((n:ℝ)-1)*|x n|+K/(n:ℝ)^alpha/n := by
        have z := mul_le_mul_of_nonneg_left t h0.le
        rw [mul_add,←mul_assoc,show (n:ℝ)*(1-r/n) = n-r by field_simp,
          show (n:ℝ)*(K/(n:ℝ)^alpha/(n:ℝ)^2) = K/(n:ℝ)^alpha/n by field_simp] at z
        exact z.trans (by gcongr)
      have u : K/(n:ℝ)^alpha/n + D/((n:ℝ)+1)^alpha ≤ D/(n:ℝ)^alpha := by
        have w := lowerRatio (by linarith : 2 ≤ (n:ℝ)+1) lo.le (by linarith)
        rw [add_sub_cancel_right] at w
        have v : D/((n:ℝ)+1)^alpha ≤ D*(1-alpha/(n+1:ℝ))/(n:ℝ)^alpha := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          convert mul_le_mul_of_nonneg_left w Dp.le using 1
          ring
        refine le_trans (add_le_add le_rfl v) ?_
        unfold D
        field_simp
        nlinarith
      rw [Nat.cast_succ,add_sub_cancel_right]
      linarith
  have h5 := big n hn
  have h0 : 0 < (n:ℝ) := by linarith
  rw [le_div_iff₀ h0]
  nlinarith [abs_nonneg (x n),show 0 ≤ D/(n:ℝ)^alpha by positivity]
#print axioms slow_alternative
#print axioms fast_bound
end Corner

