import LeanProofs.CubeTiling.Options

/-!
# Options with one label fixed

`slice_x` and `slice_p`: sums over the options with `x = z`, respectively `p = z`, agree with sums
of products of translates of the indicator `I`, up to at most `12`, outside exceptional indices.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M : ℕ} [NeZero M] {I : ZMod M → ℝ} {A B : ZMod M}

/-- Compare a sum over the members of `opts` along a line with the sum of indicator products. -/
theorem slice_aux (h01 : ∀ z, I z = 0 ∨ I z = 1) (g : ZMod M → ZMod M × ZMod M)
    (F : ZMod M → ℝ) (hF : ∀ w, |F w| ≤ 1) (bad : Finset (ZMod M))
    (hbad : ∀ w, w ∉ bad → ∀ k l, k ≠ l → ¬ Same (lab A B k (g w)) (lab A B l (g w))) :
    |(∑ w, if g w ∈ opts I A B then F w else 0) - ∑ w, F w * ∏ k, I (lab A B k (g w))| ≤
      #bad := by
  classical
  have h01' : ∀ z, 0 ≤ I z ∧ I z ≤ 1 := fun z => by
    rcases h01 z with h | h <;> rw [h] <;> norm_num
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : (#bad : ℝ) = ∑ w, if w ∈ bad then 1 else 0 := by simp
  rw [this]
  refine Finset.sum_le_sum fun w _ => ?_
  have hP0 : 0 ≤ ∏ k, I (lab A B k (g w)) := Finset.prod_nonneg fun k _ => (h01' _).1
  have hP1 : ∏ k, I (lab A B k (g w)) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => (h01' _).1) fun k _ => (h01' _).2
  by_cases hall : ∀ k, I (lab A B k (g w)) = 1
  · have hP : ∏ k, I (lab A B k (g w)) = 1 := Finset.prod_eq_one fun k _ => hall k
    by_cases hw : w ∈ bad
    · rw [ite_eq_left hw, hP, mul_one]
      split_ifs
      · simp
      · rw [zero_sub, abs_neg]; exact hF w
    · rw [ite_eq_left (mem_opts.2 ⟨hall, hbad w hw⟩), hP]; simp [hw]
  · have hP : ∏ k, I (lab A B k (g w)) = 0 := by
      push_neg at hall
      obtain ⟨k, hk⟩ := hall
      exact Finset.prod_eq_zero (mem_univ k) ((h01 _).resolve_right hk)
    rw [ite_eq_right fun h => hall (mem_opts.1 h).1, hP]
    simp only [mul_zero, sub_zero, abs_zero]; split_ifs <;> norm_num

theorem pair_cases {P : Fin 4 → Fin 4 → Prop} (hs : ∀ k l, P k l → P l k)
    (h01 : ¬ P 0 1) (h02 : ¬ P 0 2) (h03 : ¬ P 0 3) (h12 : ¬ P 1 2) (h13 : ¬ P 1 3)
    (h23 : ¬ P 2 3) : ∀ k l, k ≠ l → ¬ P k l := by
  intro k l hkl hP
  have hP' := hs k l hP
  have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h4 k with rfl | rfl | rfl | rfl <;> rcases h4 l with rfl | rfl | rfl | rfl <;> tauto

/-- Options with `x = z`, summed over `p`. Exceptional: `A = 2 z`, `B = -1 - z`. -/
theorem slice_x (h01 : ∀ z, I z = 0 ∨ I z = 1) (hs : ∀ z, I (-1 - z) = I z) (hA : A ≠ -1)
    (z : ZMod M) (F : ZMod M → ℝ) (hF : ∀ w, |F w| ≤ 1) (e1 : A ≠ 2 * z) (e2 : B ≠ -1 - z) :
    |(∑ w, if (z, w) ∈ opts I A B then F w else 0) -
      I z * I (A - z) * ∑ w, F w * I w * I (w + (-1 - z - B))| ≤ 12 := by
  classical
  let L : List (ZMod M) := [z, -1 - z, A - z, -1 - A + z, B, 2 * z + B + 1, 2 * z + B - A, B + 1 + A]
  let bad : Finset (ZMod M) := L.toFinset ∪ univ.filter fun w => 2 * w = z + B
  have hb : (#bad : ℝ) ≤ 12 := by
    have h1 : #bad ≤ 8 + 2 :=
      (card_union_le _ _).trans (add_le_add (List.toFinset_card_le _) (card_two_mul _))
    exact_mod_cast h1.trans (by norm_num)
  have h := slice_aux (A := A) (B := B) h01 (fun w => (z, w)) F hF bad (by
    intro w hw
    simp only [bad, L, mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_filter, mem_univ, true_and, not_or] at hw
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, a9⟩ := hw
    refine pair_cases (P := fun k l => Same (lab A B k (z, w)) (lab A B l (z, w)))
      (fun _ _ h => h.comm) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (h | h)
      · exact e1 (by change z = A - z at h; first | linear_combination h | linear_combination -h)
      · exact hA (by change z = -1 - (A - z) at h; first | linear_combination h | linear_combination -h)
    · rintro (h | h)
      · exact a1 h.symm
      · exact a2 (by change z = -1 - w at h; first | linear_combination h | linear_combination -h)
    · rintro (h | h)
      · exact a5 (by change z = z + B - w at h; first | linear_combination h | linear_combination -h)
      · exact a6 (by change z = -1 - (z + B - w) at h; first | linear_combination h | linear_combination -h)
    · rintro (h | h)
      · exact a3 h.symm
      · exact a4 (by change A - z = -1 - w at h; first | linear_combination h | linear_combination -h)
    · rintro (h | h)
      · exact a7 (by change A - z = z + B - w at h; first | linear_combination h | linear_combination -h)
      · exact a8 (by change A - z = -1 - (z + B - w) at h; first | linear_combination h | linear_combination -h)
    · rintro (h | h)
      · exact a9 (by change w = z + B - w at h; first | linear_combination h | linear_combination -h)
      · exact e2 (by change w = -1 - (z + B - w) at h; first | linear_combination h | linear_combination -h))
  refine le_trans (le_of_eq ?_) (h.trans hb)
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_four]
  show _ = F w * (I z * I (A - z) * I w * I (z + B - w))
  rw [← hs (z + B - w), show -1 - (z + B - w) = w + (-1 - z - B) by ring]; ring

/-- Options with `p = z`, summed over `x`. Exceptional: `B = z`, `A + B = z - 1`. -/
theorem slice_p (h01 : ∀ z, I z = 0 ∨ I z = 1) (hs : ∀ z, I (-1 - z) = I z) (hA : A ≠ -1)
    (z : ZMod M) (F : ZMod M → ℝ) (hF : ∀ w, |F w| ≤ 1) (e1 : B ≠ z) (e2 : A + B ≠ z - 1) :
    |(∑ w, if (w, z) ∈ opts I A B then F w else 0) -
      I z * ∑ w, F w * I w * (I (w + (-1 - A)) * I (w + (B - z)))| ≤ 12 := by
  classical
  let L : List (ZMod M) := [z, -1 - z, A - z, A + 1 + z, 2 * z - B, -1 - B]
  let bad : Finset (ZMod M) := L.toFinset ∪ ((univ.filter fun w => 2 * w = A) ∪
    ((univ.filter fun w => 2 * w = -1 - B + z) ∪ univ.filter fun w => 2 * w = A - B + z))
  have hb : (#bad : ℝ) ≤ 12 := by
    have h1 : #bad ≤ 6 + (2 + (2 + 2)) :=
      (card_union_le _ _).trans (add_le_add (List.toFinset_card_le _)
        ((card_union_le _ _).trans (add_le_add (card_two_mul _)
          ((card_union_le _ _).trans (add_le_add (card_two_mul _) (card_two_mul _))))))
    exact_mod_cast h1
  have h := slice_aux (A := A) (B := B) h01 (fun w => (w, z)) F hF bad (by
    intro w hw
    simp only [bad, L, mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_filter, mem_univ, true_and, not_or] at hw
    obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8, a9⟩ := hw
    refine pair_cases (P := fun k l => Same (lab A B k (w, z)) (lab A B l (w, z)))
      (fun _ _ h => h.comm) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (h | h)
      · exact a7 (by change w = A - w at h; first | linear_combination h | linear_combination -h)
      · exact hA (by change w = -1 - (A - w) at h; first | linear_combination h | linear_combination -h)
    · rintro (h | h)
      · exact a1 h
      · exact a2 h
    · rintro (h | h)
      · exact e1 (by change w = w + B - z at h; first | linear_combination h | linear_combination -h)
      · exact a8 (by change w = -1 - (w + B - z) at h; first | linear_combination h | linear_combination -h)
    · rintro (h | h)
      · exact a3 (by change A - w = z at h; first | linear_combination h | linear_combination -h)
      · exact a4 (by change A - w = -1 - z at h; first | linear_combination h | linear_combination -h)
    · rintro (h | h)
      · exact a9 (by change A - w = w + B - z at h; first | linear_combination h | linear_combination -h)
      · exact e2 (by change A - w = -1 - (w + B - z) at h; first | linear_combination h | linear_combination -h)
    · rintro (h | h)
      · exact a5 (by change z = w + B - z at h; first | linear_combination h | linear_combination -h)
      · exact a6 (by change z = -1 - (w + B - z) at h; first | linear_combination h | linear_combination -h))
  refine le_trans (le_of_eq ?_) (h.trans hb)
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_four]
  show _ = F w * (I w * I (A - w) * I z * I (w + B - z))
  rw [← hs (A - w), show -1 - (A - w) = w + (-1 - A) by ring, show w + B - z = w + (B - z) by ring]
  ring

/-- A trivial bound that is used at exceptional indices. -/
theorem slice_trivial (g : ZMod M → ZMod M × ZMod M) (F : ZMod M → ℝ) (hF : ∀ w, |F w| ≤ 1) :
    |∑ w, if g w ∈ opts I A B then F w else 0| ≤ M := by
  classical
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans (by simp [ZMod.card])
  split_ifs
  · exact hF w
  · simp

end CubeTiling
