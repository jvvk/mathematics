import LeanProofs.SortTime.RectEvents

/-! Conditional failure estimates on randomly selected submatrices. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical

theorem prob_by_fibres {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι]
    (P : α → Prop) (W : ι → α → ℝ) (bad : ι → α → Prop) (L : ℝ) (hL : 0 ≤ L)
    (hw : ∀ i x, 0 ≤ W i x) (hs : ∀ x, ∑ i, W i x ≤ 1)
    (hm : ∀ i, avg (fun x => W i x * ind (bad i) x) ≤ avg (W i) * L)
    (hp : ∀ x, P x → ∃ i, W i x = 1 ∧ bad i x) : prob P ≤ L := by
  have hpoint (x) : ind P x ≤ ∑ i, W i x * ind (bad i) x := by
    have hn (i) (_ : i ∈ univ) : 0 ≤ W i x * ind (bad i) x :=
      mul_nonneg (hw _ _) (by unfold ind; split <;> norm_num)
    unfold ind
    split
    · next h =>
        obtain ⟨i, hi, hb⟩ := hp x h
        have hh := single_le_sum hn (mem_univ i)
        unfold ind at hh
        rw [hi, ite_eq_left hb, one_mul] at hh
        exact hh
    · exact sum_nonneg hn
  refine le_trans (avg_mono hpoint) ?_
  rw [avg_sum (fun i x => W i x * ind (bad i) x)]
  apply le_trans (sum_le_sum (fun i _ => hm i))
  rw [← sum_mul,← avg_sum]
  have h1 := (avg_mono hs).trans_eq (avg_const _)
  exact (mul_le_mul_of_nonneg_right h1 hL).trans_eq (one_mul L)

variable {m n h r N : ℕ}

theorem slice_risk {a b : ℕ} (f : Fin a → Fin m) (g : Fin b → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (W : Mat m n → ℝ) (P : Mat b a → Prop)
    (R : Set (Fin m)) (ha : ∀ i, f i ∉ R) (hb : ∀ j, h ≤ (g j).val)
    (hex : ∀ A B, (∀ i j, j.val < h ∨ i ∈ R → A i j = B i j) → W A = W B) :
    avg (fun M => W M * ind (fun A => P (tr (slice A f g))) M) = avg W * prob P := by
  have he := exposure_independent hf hg h R ha hb W (ind P) hex
  have hc : (Fintype.card (Mat b a) : ℝ) = 2 ^ (b * a) := by simp [Mat,← pow_mul, Nat.mul_comm]
  unfold prob avg
  rw [hc, div_mul_eq_mul_div]
  exact congrArg (fun x : ℝ => x / Fintype.card (Mat m n)) he

theorem suffix_risk (hh : h ≤ n) {g : Fin N → Fin n} (hg : Shift g h)
    (P : Mat N m → Prop) :
    prob (fun M : Mat m n => P (tr (slice M (perm (initial hh M)) g))) ≤ prob P := by
  let W := fun (X : Mat m h) (A : Mat m n) => if initial hh A = X then (1 : ℝ) else 0
  let bad := fun (X : Mat m h) (A : Mat m n) => P (tr (slice A (perm X) g))
  apply prob_by_fibres _ W bad
  · exact avg_nonneg _ (fun _ => by split <;> norm_num)
  · intro _ _; unfold W; split <;> norm_num
  · intro A; simp [W]
  · intro X
    apply le_of_eq
    exact slice_risk (h := h) (perm X) g (perm X).injective hg.mono.injective
      (W X) P ∅ (by simp) (fun j => by have := hg j; omega) (by
        intro A B hab
        have he : initial hh A = initial hh B := funext fun i => funext fun j =>
          hab i (Fin.castLE hh j) (Or.inl j.isLt)
        unfold W; rw [he])
  · intro M hm
    exact ⟨initial hh M, ite_eq_left rfl, hm⟩

theorem retained_risk (hh : h ≤ n) {a : Mat m h → ℕ}
    (P : ∀ t : Fibres n a r, Mat t.val.2.card (a t.val.1) → Prop)
    (L : ℝ) (hL : 0 ≤ L) (hb : ∀ t, prob (P t) ≤ L) :
    prob (fun M : Mat m n => ∃ t : Fibres n a r, exposed hh r M = t.val ∧
      P t (tr (slice M (pickedRows t) (sqMap t.val.2)))) ≤ L := by
  let bad := fun t M => P t (tr (slice M (pickedRows t) (sqMap t.val.2)))
  have hw (t : Fibres n a r) (A) : 0 ≤ fibreWeight hh t A := by
    unfold fibreWeight; split <;> norm_num
  refine prob_by_fibres _ (fun t => fibreWeight hh t) bad L hL hw (fibre_sum hh (Equiv.refl _)) ?_ ?_
  · intro t
    apply le_trans _ (mul_le_mul_of_nonneg_left (hb t) (avg_nonneg _ (hw t)))
    exact (slice_risk (h := h) (pickedRows t) (sqMap t.val.2)
      ((perm _).injective.comp (picked_shift t).mono.injective)
      (t.val.2.orderEmbOfFin rfl).injective (fibreWeight hh t) (P t)
      (topRows r t.val.1) (picked_outside t)
      (fun j => t.property.2.2.2 _ (orderEmbOfFin_mem _ rfl j))
      (fibre_measurable hh t)).le
  · rintro M ⟨t, he, ht⟩
    exact ⟨t, ite_eq_left he, ht⟩

end
end SortTime
