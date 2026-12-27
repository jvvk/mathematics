import LeanProofs.CubeTiling.Counts

/-!
# Lemmas 7.1 and 7.2 (unnormalised)

`T I A B k z G` sums `G` over the options in which the role `k` has label `z`.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

/-- Sum of `G` over the options with label `z` in role `k`. -/
noncomputable def T (I : ZMod M → ℝ) (A B : ZMod M) (k : Fin 4) (z : ZMod M)
    (G : ZMod M × ZMod M → ℝ) : ℝ :=
  ∑ o ∈ opts I A B, if lab A B k o = z then G o else 0

variable {I : ZMod M → ℝ} {A B : ZMod M}

theorem T_zero (z : ZMod M) (G : ZMod M × ZMod M → ℝ) :
    T I A B 0 z G = ∑ w, if (z, w) ∈ opts I A B then G (z, w) else 0 := by
  classical
  have h : T I A B 0 z G = ∑ o, if o ∈ opts I A B then (if o.1 = z then G o else 0) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]; rfl
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single z]
  · exact Finset.sum_congr rfl fun w _ => by simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun w _ => by simp [hb]
  · simp

theorem T_two (z : ZMod M) (G : ZMod M × ZMod M → ℝ) :
    T I A B 2 z G = ∑ w, if (w, z) ∈ opts I A B then G (w, z) else 0 := by
  classical
  have h : T I A B 2 z G = ∑ o, if o ∈ opts I A B then (if o.2 = z then G o else 0) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]; rfl
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Exchange of `p` and `q`. -/
theorem T_swapPQ (k : Fin 4) (z : ZMod M) (G : ZMod M × ZMod M → ℝ) :
    T I A B (Equiv.swap 2 3 k) z G = T I A B k z fun o => G (swapPQ B o) := by
  unfold T
  rw [← sum_swapPQ I A B]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [lab_swapPQ, Equiv.swap_apply_self]

/-- Exchange of `x` and `y`: role `1` becomes role `0` of the dual parameters. -/
theorem T_one (hI : ∀ z, I (-1 - z) = I z) (z : ZMod M) (G : ZMod M × ZMod M → ℝ) :
    T I A B 1 z G = T I A (dual A B) 0 z fun o => G (swapXY A o) := by
  unfold T
  rw [← sum_swapXY hI A B]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [lab_swapXY, swapXY_invol]; simp

theorem T_two_dual (hI : ∀ z, I (-1 - z) = I z) (z : ZMod M) (G : ZMod M × ZMod M → ℝ) :
    T I A B 2 z G = T I A (dual A B) 2 (-1 - z) fun o => G (swapXY A o) := by
  unfold T
  rw [← sum_swapXY hI A B]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [lab_swapXY, swapXY_invol]
  have : (-1 - lab A B 2 o = -1 - z) ↔ lab A B 2 o = z := by
    constructor
    · intro h; linear_combination -h
    · rintro rfl; rfl
  simp [this]

namespace Setting

variable {R : ZMod M → ℝ} {r e : ℝ} {J : Finset (Fin m)} {A B : Fin m → ZMod M}
variable (S : Setting I R r e J A B)
include S

/-- The main error unit. -/
theorem unit_facts : 0 < e * M * M ∧ 12 * (M : ℝ) ≤ e * M * M ∧ e ^ 2 * M * M ≤ e * M * M ∧
    0 < e * M := by
  have hM := S.Mpos
  have h0 := S.e0
  refine ⟨by positivity, mul_le_mul_of_nonneg_right S.big hM.le, ?_, by positivity⟩
  have : e ^ 2 ≤ e := by nlinarith [S.e1]
  gcongr

theorem abs_wsum (F : ZMod M → ℝ) (hF : ∀ w, |F w| ≤ 1) : |∑ w, F w| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun w _ => hF w).trans ?_)
  simp [ZMod.card]

theorem abs_FII (F : ZMod M → ℝ) (hF : ∀ w, |F w| ≤ 1) (g : ZMod M → ℝ)
    (hg : ∀ w, 0 ≤ g w ∧ g w ≤ 1) (w : ZMod M) : |F w * g w| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (hg w).1]
  exact mul_le_one₀ (hF w) (hg w).1 (hg w).2

/-- `slice_x` for all indices, with the exceptional ones paid for. -/
theorem xslice (i : Fin m) (z : ZMod M) (F : ZMod M → ℝ) (hF : ∀ w, |F w| ≤ 1) :
    |T I (A i) (B i) 0 z (fun o => F o.2) -
      I z * I (A i - z) * ∑ w, F w * I w * I (w + (-1 - z - B i))| ≤
      12 + 2 * M * ((if A i = 2 * z then 1 else 0) + if B i = -1 - z then 1 else 0) := by
  have hM := S.Mpos
  rw [T_zero]
  by_cases h : A i ≠ 2 * z ∧ B i ≠ -1 - z
  · have := slice_x S.I01 S.Isymm (S.Ane i) z F hF h.1 h.2
    simpa [h.1, h.2] using this
  · have h1 := slice_trivial (I := I) (A := A i) (B := B i) (fun w => (z, w)) F hF
    have h2 : |I z * I (A i - z) * ∑ w, F w * I w * I (w + (-1 - z - B i))| ≤ M := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (S.abs_wsum _ fun w => ?_)
      · rw [abs_mul, abs_of_nonneg (S.I_mem _).1, abs_of_nonneg (S.I_mem _).1]
        exact mul_le_one₀ (S.I_mem _).2 (S.I_mem _).1 (S.I_mem _).2
      · rw [mul_assoc]
        exact S.abs_FII F hF (fun w => I w * I (w + (-1 - z - B i)))
          (fun w => ⟨mul_nonneg (S.I_mem _).1 (S.I_mem _).1,
            mul_le_one₀ (S.I_mem _).2 (S.I_mem _).1 (S.I_mem _).2⟩) w
    have h3 : (1 : ℝ) ≤ (if A i = 2 * z then 1 else 0) + if B i = -1 - z then 1 else 0 := by
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp only [h, if_true] <;> split_ifs <;> norm_num
    refine (abs_sub _ _).trans ?_
    nlinarith

theorem pslice (i : Fin m) (z : ZMod M) (F : ZMod M → ℝ) (hF : ∀ w, |F w| ≤ 1) :
    |T I (A i) (B i) 2 z (fun o => F o.1) -
      I z * ∑ w, F w * I w * (I (w + (-1 - A i)) * I (w + (B i - z)))| ≤
      12 + 2 * M * ((if B i = z then 1 else 0) + if A i + B i = z - 1 then 1 else 0) := by
  have hM := S.Mpos
  rw [T_two]
  by_cases h : B i ≠ z ∧ A i + B i ≠ z - 1
  · have := slice_p S.I01 S.Isymm (S.Ane i) z F hF h.1 h.2
    simpa [h.1, h.2] using this
  · have h1 := slice_trivial (I := I) (A := A i) (B := B i) (fun w => (w, z)) F hF
    have h2 : |I z * ∑ w, F w * I w * (I (w + (-1 - A i)) * I (w + (B i - z)))| ≤ M := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (S.abs_wsum _ fun w => ?_)
      · rw [abs_of_nonneg (S.I_mem _).1]; exact (S.I_mem _).2
      · rw [mul_assoc]
        exact S.abs_FII F hF (fun w => I w * (I (w + (-1 - A i)) * I (w + (B i - z))))
          (fun w => ⟨mul_nonneg (S.I_mem _).1 (mul_nonneg (S.I_mem _).1 (S.I_mem _).1),
            mul_le_one₀ (S.I_mem _).2 (mul_nonneg (S.I_mem _).1 (S.I_mem _).1)
              (mul_le_one₀ (S.I_mem _).2 (S.I_mem _).1 (S.I_mem _).2)⟩) w
    have h3 : (1 : ℝ) ≤ (if B i = z then 1 else 0) + if A i + B i = z - 1 then 1 else 0 := by
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp only [h, if_true] <;> split_ifs <;> norm_num
    refine (abs_sub _ _).trans ?_
    nlinarith

/-- The total error of the slices over all indices. -/
theorem sum_err {P Q : Fin m → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : (#(J.filter P) : ℝ) ≤ e ^ 2 * M) (hQ : (#(J.filter Q) : ℝ) ≤ e ^ 2 * M) :
    ∑ i ∈ J, ((12 : ℝ) + 2 * M * ((if P i then 1 else 0) + if Q i then 1 else 0)) ≤
      5 * (e * M * M) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
  have := S.Jle
  nlinarith

/-- The number of options of a group. -/
theorem card_opts (i : Fin m) :
    |(#(opts I (A i) (B i)) : ℝ) - M ^ 2 * r ^ 4| ≤ 12 * (e * M * M) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  have hr2 : 0 ≤ r ^ 2 ∧ r ^ 2 ≤ 1 := ⟨by positivity, pow_le_one₀ S.r0.le S.r1⟩
  have e1 : (#(opts I (A i) (B i)) : ℝ) = ∑ z, T I (A i) (B i) 0 z fun _ => 1 := by
    unfold T; rw [Finset.sum_comm]; simp
  let c : ZMod M → ℝ := fun z => ∑ w, 1 * I w * I (w + (-1 - z - B i))
  have hc : ∀ z, |c z - M * r ^ 2| ≤ 3 * (e * M) + 2 * M * if z = -1 - B i then 1 else 0 := by
    intro z
    by_cases h : z = -1 - B i
    · have hc1 : |c z| ≤ M := S.abs_wsum _ fun w => by
        rw [one_mul, abs_mul, abs_of_nonneg (S.I_mem _).1, abs_of_nonneg (S.I_mem _).1]
        exact mul_le_one₀ (S.I_mem _).2 (S.I_mem _).1 (S.I_mem _).2
      have : |(M : ℝ) * r ^ 2| ≤ M := by
        rw [abs_of_nonneg (by positivity)]; nlinarith
      rw [ite_eq_left h]
      exact (abs_sub _ _).trans (by linarith)
    · have hb : -1 - z - B i ≠ 0 := fun h' => h (by linear_combination -h')
      have := S.count2 hb
      simpa [c, h] using this
  have hII : |∑ z, I z * I (A i - z) - M * r ^ 2| ≤ 3 * (e * M) := by
    have hb : -1 - A i ≠ 0 := fun h' => S.Ane i (by linear_combination -h')
    have := S.count2 hb
    convert this using 4 with z
    rw [← S.Isymm (A i - _)]; congr 1; ring
  have h5 : |∑ z, (T I (A i) (B i) 0 z (fun _ => 1) - I z * I (A i - z) * (M * r ^ 2))| ≤
      ∑ z, ((12 + 2 * M * ((if A i = 2 * z then 1 else 0) + if B i = -1 - z then 1 else 0)) +
        (3 * (e * M) + 2 * M * if z = -1 - B i then 1 else 0)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    have hs := S.xslice i z (fun _ => 1) (by simp)
    have : T I (A i) (B i) 0 z (fun _ => 1) - I z * I (A i - z) * (M * r ^ 2) =
        (T I (A i) (B i) 0 z (fun _ => 1) - I z * I (A i - z) * c z) +
        I z * I (A i - z) * (c z - M * r ^ 2) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add hs ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (S.I_mem _).1, abs_of_nonneg (S.I_mem _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (S.I_mem _).2 (S.I_mem _).1 (S.I_mem _).2)).trans (hc z)
  have h6 : ∑ z, (((12 : ℝ) + 2 * M * ((if A i = 2 * z then 1 else 0) +
      if B i = -1 - z then 1 else 0)) + (3 * (e * M) + 2 * M * if z = -1 - B i then 1 else 0)) ≤
      M * 12 + 2 * M * (2 + 1) + (M * (3 * (e * M)) + 2 * M * 1) := by
    have a1 : (#(univ.filter fun z : ZMod M => A i = 2 * z) : ℝ) ≤ 2 := by
      have := card_two_mul (A i)
      simp only [eq_comm (a := A i)]; exact_mod_cast this
    have a2 : (#(univ.filter fun z : ZMod M => B i = -1 - z) : ℝ) ≤ 1 := by
      have : #(univ.filter fun z : ZMod M => B i = -1 - z) ≤ 1 :=
        Finset.card_le_one.2 fun x hx y hy => by
          simp only [mem_filter, mem_univ, true_and] at hx hy
          linear_combination hx - hy
      exact_mod_cast this
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have a3 : #(univ.filter fun z : ZMod M => z = -1 - B i) = 1 := by
      rw [Finset.filter_eq']; simp
    rw [a3]
    push_cast
    have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity : 0 ≤ 2 * (M : ℝ))
    linarith
  have h7 : ∑ z, (T I (A i) (B i) 0 z (fun _ => 1) - I z * I (A i - z) * (M * r ^ 2)) =
      #(opts I (A i) (B i)) - (∑ z, I z * I (A i - z)) * (M * r ^ 2) := by
    rw [Finset.sum_sub_distrib, ← e1, Finset.sum_mul]
  rw [h7] at h5
  have h8 := h5.trans h6
  have h9 : |(∑ z, I z * I (A i - z) - M * r ^ 2) * (M * r ^ 2)| ≤ 3 * (e * M) * M := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M : ℝ) * r ^ 2)]
    exact mul_le_mul hII (by nlinarith) (by positivity) (by positivity)
  rw [abs_le] at h8 h9 ⊢
  constructor <;> nlinarith [h8.1, h8.2, h9.1, h9.2]

end Setting

end CubeTiling
