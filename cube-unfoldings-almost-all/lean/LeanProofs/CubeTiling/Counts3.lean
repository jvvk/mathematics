import LeanProofs.CubeTiling.Counts2

/-!
# Lemmas 7.1(2) and 7.2, unnormalised, for all roles
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

namespace Setting

variable {I R : ZMod M → ℝ} {r e : ℝ} {J : Finset (Fin m)} {A B : Fin m → ZMod M}
variable (S : Setting I R r e J A B)
include S

theorem rpow_mem (k : ℕ) : 0 ≤ r ^ k ∧ r ^ k ≤ 1 := ⟨pow_nonneg S.r0.le _, pow_le_one₀ S.r0.le S.r1⟩

theorem II_mem (u v : ZMod M) : 0 ≤ I u * I v ∧ I u * I v ≤ 1 :=
  ⟨mul_nonneg (S.I_mem _).1 (S.I_mem _).1, mul_le_one₀ (S.I_mem _).2 (S.I_mem _).1 (S.I_mem _).2⟩

theorem cnt2 (b : ZMod M) : |∑ w, 1 * I w * I (w + b) - M * r ^ 2| ≤
    3 * (e * M) + 2 * M * if b = 0 then 1 else 0 := by
  have hM := S.Mpos
  have h4 := S.unit_facts.2.2.2
  by_cases h : b = 0
  · have h1 : |∑ w, 1 * I w * I (w + b)| ≤ M := S.abs_wsum _ fun w => by
      rw [one_mul, abs_of_nonneg (S.II_mem _ _).1]; exact (S.II_mem _ _).2
    have h2 : |(M : ℝ) * r ^ 2| ≤ M := by
      rw [abs_of_nonneg (mul_nonneg hM.le (S.rpow_mem 2).1)]
      exact mul_le_of_le_one_right hM.le (S.rpow_mem 2).2
    rw [ite_eq_left h]
    exact (abs_sub _ _).trans (by linarith)
  · simpa [h] using S.count2 h

theorem cnt3 {b : ZMod M} (hb : b ≠ 0) (c : ZMod M) :
    |∑ w, 1 * I w * (I (w + b) * I (w + c)) - M * r ^ 3| ≤
    4 * (e * M) + 2 * M * ((if c = 0 then 1 else 0) + if b = c then 1 else 0) := by
  have hM := S.Mpos
  have h4 := S.unit_facts.2.2.2
  by_cases h : c ≠ 0 ∧ b ≠ c
  · simpa [h.1, h.2] using S.count3 hb h.1 h.2
  · have h1 : |∑ w, 1 * I w * (I (w + b) * I (w + c))| ≤ M := S.abs_wsum _ fun w => by
      rw [one_mul, abs_of_nonneg (mul_nonneg (S.I_mem _).1 (S.II_mem _ _).1)]
      exact mul_le_one₀ (S.I_mem _).2 (S.II_mem _ _).1 (S.II_mem _ _).2
    have h2 : |(M : ℝ) * r ^ 3| ≤ M := by
      rw [abs_of_nonneg (mul_nonneg hM.le (S.rpow_mem 3).1)]
      exact mul_le_of_le_one_right hM.le (S.rpow_mem 3).2
    have h3 : (1 : ℝ) ≤ (if c = 0 then 1 else 0) + if b = c then 1 else 0 := by
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp only [h, if_true] <;> split_ifs <;> norm_num
    refine (abs_sub _ _).trans ?_
    nlinarith

theorem sum_if {P : Fin m → Prop} [DecidablePred P] (hP : (#(J.filter P) : ℝ) ≤ e ^ 2 * M) :
    ∑ i ∈ J, 2 * (M : ℝ) * (if P i then 1 else 0) ≤ 2 * (e * M * M) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  rw [← Finset.mul_sum, Finset.sum_boole]
  nlinarith

theorem sum_const_le {c : ℝ} (hc : 0 ≤ c) : ∑ _i ∈ J, c * (e * M) ≤ c * (e * M * M) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have := S.Jle
  have h4 := S.unit_facts.2.2.2
  nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hc h4.le)]

theorem filt {P Q : Fin m → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i ↔ Q i)
    (hQ : (#(J.filter Q) : ℝ) ≤ e ^ 2 * M) : (#(J.filter P) : ℝ) ≤ e ^ 2 * M := by
  rwa [Finset.filter_congr fun i _ => h i]

theorem err0 (z : ZMod M) (F : Fin m → ZMod M → ℝ) (hF : ∀ i w, |F i w| ≤ 1) :
    ∑ i ∈ J, |T I (A i) (B i) 0 z (fun o => F i o.2) -
      I z * I (A i - z) * ∑ w, F i w * I w * I (w + (-1 - z - B i))| ≤ 5 * (e * M * M) :=
  (Finset.sum_le_sum fun i _ => S.xslice i z (F i) (hF i)).trans
    (S.sum_err (S.multA _) (S.multB _))

theorem err2 (z : ZMod M) (F : Fin m → ZMod M → ℝ) (hF : ∀ i w, |F i w| ≤ 1) :
    ∑ i ∈ J, |T I (A i) (B i) 2 z (fun o => F i o.1) -
      I z * ∑ w, F i w * I w * (I (w + (-1 - A i)) * I (w + (B i - z)))| ≤ 5 * (e * M * M) :=
  (Finset.sum_le_sum fun i _ => S.pslice i z (F i) (hF i)).trans
    (S.sum_err (S.multB _) (S.multAB _))

/-- Lemma 7.1(2) for the role `x`. -/
theorem load0 (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) 0 z (fun _ => 1) - I z * (#J * M * r ^ 3)| ≤ 14 * (e * M * M) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  have a1 := S.err0 z (fun _ _ => 1) (by simp)
  have a2 : ∑ i ∈ J, |I z * I (A i - z) *
      (∑ w, 1 * I w * I (w + (-1 - z - B i)) - M * r ^ 2)| ≤ 5 * (e * M * M) := by
    calc _ ≤ ∑ i ∈ J, (3 * (e * M) + 2 * M * if -1 - z - B i = 0 then 1 else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (S.II_mem _ _).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (S.II_mem _ _).2).trans (S.cnt2 _)
      _ ≤ 3 * (e * M * M) + 2 * (e * M * M) := by
          rw [Finset.sum_add_distrib]
          refine add_le_add (S.sum_const_le (by norm_num)) (S.sum_if ?_)
          exact S.filt (fun i => ⟨fun h => by linear_combination -h, fun h => by rw [h]; ring⟩)
            (S.multB (-1 - z))
      _ = _ := by ring
  have a3 : |I z * (M * r ^ 2) * (∑ i ∈ J, I (A i - z) - #J * r)| ≤ e * M * M := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (S.I_mem _).1 (mul_nonneg hM.le (S.rpow_mem 2).1))]
    have p1 : (M : ℝ) * r ^ 2 ≤ M := mul_le_of_le_one_right hM.le (S.rpow_mem 2).2
    have p2 : I z * (M * r ^ 2) ≤ M :=
      (mul_le_of_le_one_left (mul_nonneg hM.le (S.rpow_mem 2).1) (S.I_mem _).2).trans p1
    exact (mul_le_mul p2 (S.avgA z) (abs_nonneg _) hM.le).trans_eq (by ring)
  have key : ∑ i ∈ J, T I (A i) (B i) 0 z (fun _ => 1) - I z * (#J * M * r ^ 3) =
      ∑ i ∈ J, (T I (A i) (B i) 0 z (fun _ => 1) -
        I z * I (A i - z) * ∑ w, 1 * I w * I (w + (-1 - z - B i))) +
      ∑ i ∈ J, I z * I (A i - z) * (∑ w, 1 * I w * I (w + (-1 - z - B i)) - M * r ^ 2) +
      I z * (M * r ^ 2) * (∑ i ∈ J, I (A i - z) - #J * r) := by
    simp only [Finset.sum_sub_distrib, mul_sub, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [key]
  refine (abs_add_three _ _ _).trans ?_
  have b1 := (Finset.abs_sum_le_sum_abs (fun i => T I (A i) (B i) 0 z (fun _ => 1) -
        I z * I (A i - z) * ∑ w, 1 * I w * I (w + (-1 - z - B i))) J).trans a1
  have b2 := (Finset.abs_sum_le_sum_abs (fun i => I z * I (A i - z) *
        (∑ w, 1 * I w * I (w + (-1 - z - B i)) - M * r ^ 2)) J).trans a2
  linarith

/-- Lemma 7.1(2) for the role `p`. -/
theorem load2 (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) 2 z (fun _ => 1) - I z * (#J * M * r ^ 3)| ≤ 14 * (e * M * M) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  have a1 := S.err2 z (fun _ _ => 1) (by simp)
  have a2 : ∑ i ∈ J, |I z * (∑ w, 1 * I w * (I (w + (-1 - A i)) * I (w + (B i - z))) -
      M * r ^ 3)| ≤ 8 * (e * M * M) := by
    calc _ ≤ ∑ i ∈ J, (4 * (e * M) + (2 * M * (if B i - z = 0 then 1 else 0) +
          2 * M * if -1 - A i = B i - z then 1 else 0)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (S.I_mem _).1]
          have hb : -1 - A i ≠ 0 := fun h' => S.Ane i (by linear_combination -h')
          refine (mul_le_of_le_one_left (abs_nonneg _) (S.I_mem _).2).trans
            ((S.cnt3 hb _).trans_eq (by ring))
      _ ≤ 4 * (e * M * M) + (2 * (e * M * M) + 2 * (e * M * M)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          refine add_le_add (S.sum_const_le (by norm_num)) (add_le_add (S.sum_if ?_) (S.sum_if ?_))
          · exact S.filt (fun i => sub_eq_zero) (S.multB z)
          · exact S.filt (fun i => ⟨fun h => by linear_combination -h,
              fun h => by linear_combination -h⟩) (S.multAB (z - 1))
      _ = _ := by ring
  have key : ∑ i ∈ J, T I (A i) (B i) 2 z (fun _ => 1) - I z * (#J * M * r ^ 3) =
      ∑ i ∈ J, (T I (A i) (B i) 2 z (fun _ => 1) -
        I z * ∑ w, 1 * I w * (I (w + (-1 - A i)) * I (w + (B i - z)))) +
      ∑ i ∈ J, I z * (∑ w, 1 * I w * (I (w + (-1 - A i)) * I (w + (B i - z))) - M * r ^ 3) := by
    simp only [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, nsmul_eq_mul]; ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  have b1 := (Finset.abs_sum_le_sum_abs (fun i => T I (A i) (B i) 2 z (fun _ => 1) -
        I z * ∑ w, 1 * I w * (I (w + (-1 - A i)) * I (w + (B i - z)))) J).trans a1
  have b2 := (Finset.abs_sum_le_sum_abs (fun i => I z *
        (∑ w, 1 * I w * (I (w + (-1 - A i)) * I (w + (B i - z))) - M * r ^ 3)) J).trans a2
  linarith

/-- **Lemma 7.1(2)**, unnormalised. -/
theorem load (k : Fin 4) (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) k z (fun _ => 1) - I z * (#J * M * r ^ 3)| ≤ 14 * (e * M * M) := by
  have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h4 k with rfl | rfl | rfl | rfl
  · exact S.load0 z
  · simp only [T_one S.Isymm]; exact S.dual.load0 z
  · exact S.load2 z
  · have : ∀ i, T I (A i) (B i) 3 z (fun _ => 1) = T I (A i) (B i) 2 z (fun _ => 1) := fun i =>
      T_swapPQ (I := I) (A := A i) (B := B i) 2 z fun _ => 1
    simp only [this]; exact S.load2 z

variable {f : ZMod M → ℝ} (hf : ∀ w, |f w| ≤ 1) (hf0 : ∑ w, f w = 0)
  (hfI : ∀ w, f w * I w = f w)
include hf hf0 hfI

theorem canc_xp (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) 0 z (fun o => f o.2)| ≤ 12 * (e * M * M) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  have a1 := S.err0 z (fun _ => f) fun _ => hf
  have a2 := S.cancel_core f hf hf0 J subset_rfl (fun i => {-1 - z - B i}) 1 (by norm_num)
    (fun _ _ => Finset.card_singleton _) (fun g => ?_) (fun i => I z * I (A i - z))
    fun i => by rw [abs_of_nonneg (S.II_mem _ _).1]; exact (S.II_mem _ _).2
  · simp only [Finset.prod_singleton] at a2
    have b1 := (Finset.abs_sum_le_sum_abs (fun i => T I (A i) (B i) 0 z (fun o => f o.2) -
        I z * I (A i - z) * ∑ w, f w * I w * I (w + (-1 - z - B i))) J).trans a1
    simp only [hfI, Finset.sum_sub_distrib] at b1
    rw [abs_le] at *
    constructor <;> linarith [a2.1, a2.2, b1.1, b1.2]
  · refine (S.filt (Q := fun i => B i = -1 - z - g) (fun i => ?_) (S.multB _)).trans ?_
    · rw [Finset.mem_singleton]
      exact ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
    · nlinarith [sq_nonneg e]

theorem canc_px (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) 2 z (fun o => f o.1)| ≤ 12 * (e * M * M) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  have a1 := S.err2 z (fun _ => f) fun _ => hf
  let s := J.filter fun i => ¬ (A i + B i = z - 1)
  have a2 := S.cancel_core f hf hf0 s (Finset.filter_subset _ _)
    (fun i => {-1 - A i, B i - z}) 2 (by norm_num)
    (fun i hi => Finset.card_pair fun h => (mem_filter.1 hi).2 (by linear_combination -h))
    (fun g => ?_) (fun _ => I z) fun i => by
      rw [abs_of_nonneg (S.I_mem _).1]; exact (S.I_mem _).2
  · have e2 : ∑ i ∈ s, I z * ∑ w, f w * ∏ b ∈ ({-1 - A i, B i - z} : Finset (ZMod M)), I (w + b) =
        ∑ i ∈ s, I z * ∑ w, f w * (I (w + (-1 - A i)) * I (w + (B i - z))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : -1 - A i ≠ B i - z := fun h => (mem_filter.1 hi).2 (by linear_combination -h)
      simp only [Finset.prod_pair this]
    rw [e2] at a2
    have a3 : |∑ i ∈ J.filter (fun i => A i + B i = z - 1),
        I z * ∑ w, f w * (I (w + (-1 - A i)) * I (w + (B i - z)))| ≤ e * M * M := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (M : ℝ)
        fun i _ => ?_)).trans ?_
      · rw [abs_mul, abs_of_nonneg (S.I_mem _).1]
        refine (mul_le_of_le_one_left (abs_nonneg _) (S.I_mem _).2).trans (S.abs_wsum _ ?_)
        exact S.abs_FII f hf _ fun w => S.II_mem _ _
      · rw [nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (S.multAB _) hM.le).trans h3
    have b1 := (Finset.abs_sum_le_sum_abs (fun i => T I (A i) (B i) 2 z (fun o => f o.1) -
        I z * ∑ w, f w * I w * (I (w + (-1 - A i)) * I (w + (B i - z)))) J).trans a1
    simp only [hfI, Finset.sum_sub_distrib] at b1
    have split := Finset.sum_filter_add_sum_filter_not J (fun i => A i + B i = z - 1)
      fun i => I z * ∑ w, f w * (I (w + (-1 - A i)) * I (w + (B i - z)))
    rw [← split] at b1
    rw [abs_le] at *
    constructor <;> linarith [a2.1, a2.2, b1.1, b1.2, a3.1, a3.2]
  · have hsub : (s.filter fun i => g ∈ ({-1 - A i, B i - z} : Finset (ZMod M))) ⊆
        (J.filter fun i => A i = -1 - g) ∪ J.filter fun i => B i = g + z := by
      intro i hi
      simp only [s, mem_filter, mem_insert, mem_singleton, mem_union] at hi ⊢
      rcases hi.2 with h | h
      · left; exact ⟨hi.1.1, by rw [h]; ring⟩
      · right; exact ⟨hi.1.1, by rw [h]; ring⟩
    have : (#(s.filter fun i => g ∈ ({-1 - A i, B i - z} : Finset (ZMod M))) : ℝ) ≤
        #(J.filter fun i => A i = -1 - g) + #(J.filter fun i => B i = g + z) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith [S.multA (-1 - g), S.multB (g + z)]

theorem canc_pq (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) 2 z (fun o => f (o.1 + B i - z))| ≤ 12 * (e * M * M) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  have a1 := S.err2 z (fun i w => f (w + B i - z)) fun _ _ => hf _
  have hne : ∀ i, z - B i ≠ z - 1 - A i - B i := fun i h => S.Ane i (by linear_combination h)
  have a2 := S.cancel_core f hf hf0 J subset_rfl
    (fun i => {z - B i, z - 1 - A i - B i}) 2 (by norm_num)
    (fun i _ => Finset.card_pair (hne i)) (fun g => ?_) (fun _ => I z) fun i => by
      rw [abs_of_nonneg (S.I_mem _).1]; exact (S.I_mem _).2
  · simp only [Finset.prod_pair (hne _)] at a2
    have b1 := (Finset.abs_sum_le_sum_abs _ J).trans a1
    have e2 : ∀ i, ∑ w, f (w + B i - z) * I w * (I (w + (-1 - A i)) * I (w + (B i - z))) =
        ∑ w, f w * (I (w + (z - B i)) * I (w + (z - 1 - A i - B i))) := by
      intro i
      rw [← Equiv.sum_comp (Equiv.addRight (B i - z))
        fun w => f w * (I (w + (z - B i)) * I (w + (z - 1 - A i - B i)))]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Equiv.coe_addRight]
      rw [← hfI (w + (B i - z)), show w + (B i - z) + (z - B i) = w by ring,
        show w + (B i - z) + (z - 1 - A i - B i) = w + (-1 - A i) by ring,
        show w + B i - z = w + (B i - z) by ring]
      ring
    simp only [e2, Finset.sum_sub_distrib] at b1
    rw [abs_le] at *
    constructor <;> linarith [a2.1, a2.2, b1.1, b1.2]
  · have hsub : (J.filter fun i => g ∈ ({z - B i, z - 1 - A i - B i} : Finset (ZMod M))) ⊆
        (J.filter fun i => B i = z - g) ∪ J.filter fun i => A i + B i = z - 1 - g := by
      intro i hi
      simp only [mem_filter, mem_insert, mem_singleton, mem_union] at hi ⊢
      rcases hi.2 with h | h
      · left; exact ⟨hi.1, by rw [h]; ring⟩
      · right; exact ⟨hi.1, by rw [h]; ring⟩
    have : (#(J.filter fun i => g ∈ ({z - B i, z - 1 - A i - B i} : Finset (ZMod M))) : ℝ) ≤
        #(J.filter fun i => B i = z - g) + #(J.filter fun i => A i + B i = z - 1 - g) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith [S.multB (z - g), S.multAB (z - 1 - g)]

end Setting

end CubeTiling
