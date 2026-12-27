import LeanProofs.CubeTiling.Counts3

/-!
# Lemma 7.2 for all pairs of roles, and the averaged cancellation (7.1)
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

theorem T_nonneg {I : ZMod M → ℝ} {A B : ZMod M} (k : Fin 4) (z : ZMod M) :
    0 ≤ T I A B k z fun _ => 1 :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem T_abs_le {I : ZMod M → ℝ} {A B : ZMod M} (k : Fin 4) (z : ZMod M)
    {G : ZMod M × ZMod M → ℝ} {C : ℝ} (hG : ∀ o, |G o| ≤ C) :
    |T I A B k z G| ≤ C * T I A B k z fun _ => 1 := by
  unfold T
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  split_ifs
  · simpa using hG o
  · simp

/-- Sums over the options, sorted by the label of a role. -/
theorem sum_opts_lab (I : ZMod M → ℝ) (A B : ZMod M) (k : Fin 4) (f : ZMod M → ℝ)
    (G : ZMod M × ZMod M → ℝ) :
    ∑ o ∈ opts I A B, f (lab A B k o) * G o = ∑ z, f z * T I A B k z G := by
  unfold T
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp

namespace Setting

variable {I R : ZMod M → ℝ} {r e : ℝ} {J : Finset (Fin m)} {A B : Fin m → ZMod M}
variable (S : Setting I R r e J A B)
include S

theorem abs0 (z : ZMod M) :
    ∑ i ∈ J, |T I (A i) (B i) 0 z (fun _ => 1) - I z * I (A i - z) * (M * r ^ 2)| ≤
      10 * (e * M * M) := by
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
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    ((Finset.sum_add_distrib.le).trans ((add_le_add a1 a2).trans_eq (by ring)))
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1; ring

theorem abs2 (z : ZMod M) :
    ∑ i ∈ J, |T I (A i) (B i) 2 z (fun _ => 1) - I z * (M * r ^ 3)| ≤ 13 * (e * M * M) := by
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
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    ((Finset.sum_add_distrib.le).trans ((add_le_add a1 a2).trans_eq (by ring)))
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1; ring

variable {f : ZMod M → ℝ} (hf : ∀ w, |f w| ≤ 1) (hf0 : ∑ w, f w = 0)
  (hfI : ∀ w, f w * I w = f w)
include hf hf0 hfI

theorem mean0 : ∑ i ∈ J, |∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) 0 o)| ≤
    15 * (e * M * M) * M := by
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  let g : Fin m → ℝ := fun i => ∑ w, f w * I (w + (-1 - A i))
  have hg : ∑ i ∈ J, |g i| ≤ 5 * (e * M * M) := by
    have a2 := S.cancel_core f hf hf0 J subset_rfl (fun i => {-1 - A i}) 1 (by norm_num)
      (fun _ _ => Finset.card_singleton _) (fun γ => ?_)
      (fun i => if 0 ≤ g i then 1 else -1) fun i => by split_ifs <;> simp
    · simp only [Finset.prod_singleton] at a2
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans a2)
      refine Finset.sum_congr rfl fun i _ => ?_
      change |g i| = _ * g i
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.1 h)]; ring
    · refine (S.filt (Q := fun i => A i = -1 - γ) (fun i => ?_) (S.multA _)).trans ?_
      · rw [Finset.mem_singleton]
        exact ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
      · nlinarith [sq_nonneg e]
  have key : ∀ i, ∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) 0 o) =
      ∑ z, f z * (T I (A i) (B i) 0 z (fun _ => 1) - I z * I (A i - z) * (M * r ^ 2)) +
        g i * (M * r ^ 2) := by
    intro i
    have := sum_opts_lab I (A i) (B i) 0 f fun _ => 1
    simp only [mul_one] at this
    rw [this, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h5 : I (z + (-1 - A i)) = I (A i - z) := by
      rw [← S.Isymm (A i - z)]; congr 1; ring
    rw [h5]
    linear_combination (I (A i - z) * (M * r ^ 2)) * hfI z
  calc _ ≤ ∑ i ∈ J, (∑ z, |T I (A i) (B i) 0 z (fun _ => 1) - I z * I (A i - z) * (M * r ^ 2)| +
        |g i| * M) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [key]
        refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun z _ => ?_)) ?_)
        · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf z)
        · rw [abs_mul, abs_of_nonneg (mul_nonneg hM.le (S.rpow_mem 2).1)]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hM.le (S.rpow_mem 2).2)
            (abs_nonneg _)
    _ ≤ M * (10 * (e * M * M)) + 5 * (e * M * M) * M := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul]
        refine add_le_add ((Finset.sum_le_card_nsmul _ _ _ fun z _ => S.abs0 z).trans_eq ?_)
          (mul_le_mul_of_nonneg_right hg hM.le)
        simp [ZMod.card]
    _ = _ := by ring

theorem mean2 : ∑ i ∈ J, |∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) 2 o)| ≤
    15 * (e * M * M) * M := by
  obtain ⟨h1, h2, h3, h4⟩ := S.unit_facts
  have hM := S.Mpos
  have key : ∀ i, ∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) 2 o) =
      ∑ z, f z * (T I (A i) (B i) 2 z (fun _ => 1) - I z * (M * r ^ 3)) := by
    intro i
    have := sum_opts_lab I (A i) (B i) 2 f fun _ => 1
    simp only [mul_one] at this
    rw [this]
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, hfI]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hf0]; ring
  calc _ ≤ ∑ i ∈ J, ∑ z, |T I (A i) (B i) 2 z (fun _ => 1) - I z * (M * r ^ 3)| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [key]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf z)
    _ ≤ M * (13 * (e * M * M)) := by
        rw [Finset.sum_comm]
        refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => S.abs2 z).trans_eq ?_
        simp [ZMod.card]
    _ ≤ _ := by nlinarith

variable (hfs : ∀ w, f (-1 - w) = f w)
include hfs

/-- **Lemma 7.2, (7.1)**, one role at a time. -/
theorem cancel1 (k : Fin 4) : ∑ i ∈ J, |∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) k o)| ≤
    15 * (e * M * M) * M := by
  have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h4 k with rfl | rfl | rfl | rfl
  · exact S.mean0 hf hf0 hfI
  · have : ∀ i, ∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) 1 o) =
        ∑ o ∈ opts I (A i) (CubeTiling.dual (A i) (B i)),
          f (lab (A i) (CubeTiling.dual (A i) (B i)) 0 o) := fun i => by
      rw [← sum_swapXY S.Isymm]
      simp [lab_swapXY]
    simp only [this]
    exact S.dual.mean0 hf hf0 hfI
  · exact S.mean2 hf hf0 hfI
  · have : ∀ i, ∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) 3 o) =
        ∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) 2 o) := fun i => by
      rw [← sum_swapPQ]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [lab_swapPQ, Equiv.swap_apply_right]
    simp only [this]
    exact S.mean2 hf hf0 hfI

theorem c02 (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) 0 z (fun o => f (lab (A i) (B i) 2 o))| ≤ 12 * (e * M * M) :=
  S.canc_xp hf hf0 hfI z

theorem c20 (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) 2 z (fun o => f (lab (A i) (B i) 0 o))| ≤ 12 * (e * M * M) :=
  S.canc_px hf hf0 hfI z

theorem c23 (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) 2 z (fun o => f (lab (A i) (B i) 3 o))| ≤ 12 * (e * M * M) := by
  have : ∀ i, T I (A i) (B i) 2 z (fun o => f (lab (A i) (B i) 3 o)) =
      T I (A i) (B i) 2 z (fun o => f (o.1 + B i - z)) := fun i => by
    unfold T
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs with h
    · rw [← h]; rfl
    · rfl
  simp only [this]
  exact S.canc_pq hf hf0 hfI z

theorem c03 (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) 0 z (fun o => f (lab (A i) (B i) 3 o))| ≤ 12 * (e * M * M) := by
  have : ∀ i, T I (A i) (B i) 0 z (fun o => f (lab (A i) (B i) 3 o)) =
      T I (A i) (B i) 0 z (fun o => f (lab (A i) (B i) 2 o)) := fun i => by
    have := T_swapPQ (I := I) (A := A i) (B := B i) 0 z fun o => f (lab (A i) (B i) 3 o)
    rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide] at this
    rw [this]; simp only [lab_swapPQ, Equiv.swap_apply_right]
  simp only [this]
  exact S.c02 hf hf0 hfI hfs z

theorem lab_sw (a b : ZMod M) (o : ZMod M × ZMod M) (k : Fin 4) :
    f (lab a b k (swapXY a o)) = f (lab a (CubeTiling.dual a b) (Equiv.swap 0 1 k) o) := by
  have h := lab_swapXY a (CubeTiling.dual a b) o k
  rw [dual_dual] at h
  rw [h]
  split_ifs with hk
  · rfl
  · rw [hfs]
    have : ∀ k : Fin 4, ¬(k = 0 ∨ k = 1) → Equiv.swap (0 : Fin 4) 1 k = k := by decide
    rw [this k hk]

/-- **Lemma 7.2, (7.2)**, unnormalised: the roles `h ≠ j` are not `x` and `y`. -/
theorem cancel2 (h j : Fin 4) (hhj : h ≠ j) (h01 : ¬(h = 0 ∧ j = 1)) (h10 : ¬(h = 1 ∧ j = 0))
    (z : ZMod M) :
    |∑ i ∈ J, T I (A i) (B i) h z (fun o => f (lab (A i) (B i) j o))| ≤ 12 * (e * M * M) := by
  have two : ∀ j : Fin 4, j ≠ 2 → ∀ z,
      |∑ i ∈ J, T I (A i) (B i) 2 z (fun o => f (lab (A i) (B i) j o))| ≤ 12 * (e * M * M) := by
    intro j hj z
    have h4 : ∀ k : Fin 4, k ≠ 2 → k = 0 ∨ k = 1 ∨ k = 3 := by decide
    rcases h4 j hj with rfl | rfl | rfl
    · exact S.c20 hf hf0 hfI hfs z
    · have : ∀ i, T I (A i) (B i) 2 z (fun o => f (lab (A i) (B i) 1 o)) =
          T I (A i) (CubeTiling.dual (A i) (B i)) 2 (-1 - z)
            (fun o => f (lab (A i) (CubeTiling.dual (A i) (B i)) 0 o)) := fun i => by
        rw [T_two_dual S.Isymm]
        simp only [S.lab_sw hf hf0 hfI hfs, Equiv.swap_apply_right]
      simp only [this]
      exact S.dual.c20 hf hf0 hfI hfs _
    · exact S.c23 hf hf0 hfI hfs z
  have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h4 h with rfl | rfl | rfl | rfl
  · have : ∀ k : Fin 4, 0 ≠ k → ¬(k = 1) → k = 2 ∨ k = 3 := by decide
    rcases this j hhj (fun h => h01 ⟨rfl, h⟩) with rfl | rfl
    · exact S.c02 hf hf0 hfI hfs z
    · exact S.c03 hf hf0 hfI hfs z
  · have : ∀ k : Fin 4, 1 ≠ k → ¬(k = 0) → k = 2 ∨ k = 3 := by decide
    simp only [T_one S.Isymm, S.lab_sw hf hf0 hfI hfs]
    rcases this j hhj (fun h => h10 ⟨rfl, h⟩) with rfl | rfl
    · exact S.dual.c02 hf hf0 hfI hfs z
    · exact S.dual.c03 hf hf0 hfI hfs z
  · exact two j (Ne.symm hhj) z
  · have e3 : ∀ i, T I (A i) (B i) 3 z (fun o => f (lab (A i) (B i) j o)) =
        T I (A i) (B i) 2 z (fun o => f (lab (A i) (B i) (Equiv.swap 2 3 j) o)) := fun i => by
      have := T_swapPQ (I := I) (A := A i) (B := B i) 2 z fun o => f (lab (A i) (B i) j o)
      rw [Equiv.swap_apply_left] at this
      rw [this]; simp only [lab_swapPQ]
    simp only [e3]
    refine two _ ?_ z
    have : ∀ j : Fin 4, 3 ≠ j → Equiv.swap (2 : Fin 4) 3 j ≠ 2 := by decide
    exact this j hhj

end Setting

end CubeTiling
