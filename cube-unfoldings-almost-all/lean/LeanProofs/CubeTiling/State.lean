import LeanProofs.CubeTiling.Lists

/-!
# Assigning the variables one at a time (replaces Lemma 10.4)

A cell `w` has an integer vector `c w` of coefficients. When the variables in `A` have values `t`, the
label of `w` is known if `c w` is supported on `A`; we say that `w` is placed. The invariant is that
any two cells whose difference is supported on `A` have different labels. `Δ` is a finite family of
integer vectors, and `coll` counts those that are supported on `A` and take the value zero. In the
paper the values are random. Here each value is chosen to create few collisions.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {N : ℕ} [NeZero N] {ι W Δ : Type} [Fintype ι] [Fintype W] [Fintype Δ]

/-- The value of a linear form. -/
def val (t : ι → ZMod N) (f : ι → ℤ) : ZMod N := ∑ i, (f i : ZMod N) * t i

/-- `f` is supported on `A`. -/
def In (A : Finset ι) (f : ι → ℤ) : Prop := ∀ i, i ∉ A → f i = 0

theorem In.mono {A B : Finset ι} (h : A ⊆ B) {f : ι → ℤ} (hf : In A f) : In B f :=
  fun i hi => hf i fun h' => hi (h h')

theorem In.sub {A : Finset ι} {f g : ι → ℤ} (hf : In A f) (hg : In A g) : In A (f - g) :=
  fun i hi => by simp [hf i hi, hg i hi]

theorem In.of_sub {A : Finset ι} {f g : ι → ℤ} (h : In A (f - g)) (hg : In A g) : In A f :=
  fun i hi => by have := h i hi; have := hg i hi; simp only [Pi.sub_apply] at *; omega

theorem In.symm {A : Finset ι} {f g : ι → ℤ} (h : In A (f - g)) : In A (g - f) :=
  fun i hi => by have := h i hi; simp only [Pi.sub_apply] at *; omega

theorem val_sub (t : ι → ZMod N) (f g : ι → ℤ) : val t (f - g) = val t f - val t g := by
  simp [val, sub_mul, Finset.sum_sub_distrib]

theorem val_congr {t t' : ι → ZMod N} {f : ι → ℤ} (h : ∀ i, f i ≠ 0 → t i = t' i) :
    val t f = val t' f := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hf : f i = 0
  · simp [hf]
  · rw [h i hf]

theorem val_update {t : ι → ZMod N} {i : ι} (h : t i = 0) (z : ZMod N) (f : ι → ℤ) :
    val (Function.update t i z) f = (f i : ZMod N) * z + val t f := by
  unfold val
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i), h,
    Function.update_self, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem val_update_of_eq {t : ι → ZMod N} {i : ι} (z : ZMod N) {f : ι → ℤ} (h : f i = 0) :
    val (Function.update t i z) f = val t f :=
  val_congr fun j hj => Function.update_of_ne (by rintro rfl; exact hj h) _ _

/-- The placed cells. -/
def placed (c : W → ι → ℤ) (A : Finset ι) : Finset W := univ.filter fun w => In A (c w)

theorem mem_placed {c : W → ι → ℤ} {A : Finset ι} {w : W} : w ∈ placed c A ↔ In A (c w) := by
  simp [placed]

theorem placed_mono (c : W → ι → ℤ) {A B : Finset ι} (h : A ⊆ B) : placed c A ⊆ placed c B :=
  fun _ hw => mem_placed.2 ((mem_placed.1 hw).mono h)

/-- The cells placed by the variable `i`. -/
def grp (c : W → ι → ℤ) (A : Finset ι) (i : ι) : Finset W := placed c (insert i A) \ placed c A

/-- The pairs of cells, not placed so far, whose difference becomes known with `i`. -/
def prs (c : W → ι → ℤ) (A : Finset ι) (i : ι) : Finset (W × W) := univ.filter fun q =>
  In (insert i A) (c q.1 - c q.2) ∧ c q.1 i ≠ c q.2 i ∧ ¬ In A (c q.1) ∧ ¬ In A (c q.2)

/-- The forms of `Δ` whose value is known. -/
def dec (d : Δ → ι → ℤ) (A : Finset ι) : Finset Δ := univ.filter fun δ => In A (d δ)

def coll (d : Δ → ι → ℤ) (A : Finset ι) (t : ι → ZMod N) : Finset Δ :=
  (dec d A).filter fun δ => val t (d δ) = 0

/-- The invariant. -/
structure St (c : W → ι → ℤ) (A : Finset ι) (t : ι → ZMod N) : Prop where
  zero : ∀ i, i ∉ A → t i = 0
  inj : ∀ w w', w ≠ w' → In A (c w - c w') → val t (c w) ≠ val t (c w')

theorem insert_in {A : Finset ι} {i : ι} {f : ι → ℤ} (h : In (insert i A) f) (h0 : f i = 0) :
    In A f := fun j hj => by
  by_cases hji : j = i
  · rw [hji]; exact h0
  · exact h j (by simp [hji, hj])

/-- **One greedy step.** `B` bounds from below the number of values that put all new cells in `Q`. -/
theorem greedy_step {c : W → ι → ℤ} (hc : ∀ w i, |c w i| ≤ 6) {d : Δ → ι → ℤ}
    (hd : ∀ δ i, |d δ i| ≤ 24) {A : Finset ι} {t : ι → ZMod N} (hS : St c A t) {i : ι} (hi : i ∉ A)
    (Q : Finset (ZMod N)) {a B : ℝ} (ha : 0 < a)
    (hB : B ≤ #(univ.filter fun z : ZMod N =>
      ∀ w ∈ grp c A i, (c w i : ZMod N) * z + val t (c w) ∈ Q))
    (hroom : 12 * (#(prs c A i) : ℝ) +
      6 * #(grp c A i) * #((placed c A).filter fun w => val t (c w) ∈ Q) + a ≤ B) :
    ∃ z, St c (insert i A) (Function.update t i z) ∧
      (∀ w ∈ grp c A i, val (Function.update t i z) (c w) ∈ Q) ∧
      a * #(coll d (insert i A) (Function.update t i z)) + 24 * (#(dec d A) : ℝ) ≤
        a * #(coll d A t) + 24 * #(dec d (insert i A)) := by
  have hti := hS.zero i hi
  let P := univ.filter fun z : ZMod N => ∀ w ∈ grp c A i, (c w i : ZMod N) * z + val t (c w) ∈ Q
  let U := (placed c A).filter fun w => val t (c w) ∈ Q
  let X1 := (prs c A i).biUnion fun q => univ.filter fun z : ZMod N =>
    ((c q.1 i - c q.2 i : ℤ) : ZMod N) * z = val t (c q.2) - val t (c q.1)
  let X2 := (grp c A i ×ˢ U).biUnion fun q => univ.filter fun z : ZMod N =>
    ((c q.1 i : ℤ) : ZMod N) * z = val t (c q.2) - val t (c q.1)
  have hgi : ∀ w ∈ grp c A i, c w i ≠ 0 := fun w hw h0 => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
    exact h2 (mem_placed.2 (insert_in (mem_placed.1 h1) h0))
  have hX1 : #X1 ≤ 12 * #(prs c A i) := by
    refine (Finset.card_biUnion_le_card_mul _ _ 12 fun q hq => ?_).trans (by rw [mul_comm])
    have h1 := (mem_filter.1 hq).2.2.1
    refine (card_int_mul_eq (sub_ne_zero.2 h1) _).trans ?_
    have := abs_le.1 (hc q.1 i); have := abs_le.1 (hc q.2 i); omega
  have hX2 : #X2 ≤ 6 * (#(grp c A i) * #U) := by
    refine (Finset.card_biUnion_le_card_mul _ _ 6 fun q hq => ?_).trans
      (by rw [Finset.card_product, mul_comm])
    refine (card_int_mul_eq (hgi _ (mem_product.1 hq).1) _).trans ?_
    have := abs_le.1 (hc q.1 i); omega
  let F := P \ (X1 ∪ X2)
  have hF : a ≤ #F := by
    have h1 : #P ≤ #F + (#X1 + #X2) := by
      have h : #P ≤ #F + #(X1 ∪ X2) := Finset.card_le_card_sdiff_add_card
      exact h.trans (add_le_add le_rfl (Finset.card_union_le X1 X2))
    have h2 : (#P : ℝ) ≤ #F + (12 * #(prs c A i) + 6 * (#(grp c A i) * #U)) := by
      exact_mod_cast h1.trans (add_le_add le_rfl (add_le_add hX1 hX2))
    have h3 : B ≤ #P := hB
    have h4 : 12 * (#(prs c A i) : ℝ) + 6 * #(grp c A i) * #U + a ≤ B := hroom
    linarith
  -- every value in `F` keeps the invariant
  have hgood : ∀ z ∈ F, St c (insert i A) (Function.update t i z) ∧
      ∀ w ∈ grp c A i, val (Function.update t i z) (c w) ∈ Q := by
    intro z hz
    obtain ⟨hzP, hzX⟩ := mem_sdiff.1 hz
    have hP := (mem_filter.1 hzP).2
    have hQ : ∀ w ∈ grp c A i, val (Function.update t i z) (c w) ∈ Q := fun w hw => by
      rw [val_update hti]; exact hP w hw
    refine ⟨⟨fun j hj => ?_, ?_⟩, hQ⟩
    · have : j ≠ i := by rintro rfl; exact hj (mem_insert_self _ _)
      rw [Function.update_of_ne this]
      exact hS.zero j fun h => hj (mem_insert_of_mem h)
    · -- one old cell and one new cell
      have mixed : ∀ w w', In (insert i A) (c w - c w') → ¬ In A (c w) → In A (c w') →
          val (Function.update t i z) (c w) ≠ val (Function.update t i z) (c w') := by
        intro w w' h h1 h2 heq
        have hw : w ∈ grp c A i := mem_sdiff.2 ⟨mem_placed.2 (h.of_sub (h2.mono (subset_insert _ _))),
          fun h' => h1 (mem_placed.1 h')⟩
        have h3 : val (Function.update t i z) (c w') = val t (c w') := val_update_of_eq z (h2 i hi)
        have h4 := hQ w hw
        rw [heq, h3] at h4
        rw [h3, val_update hti] at heq
        refine hzX (mem_union_right _ (mem_biUnion.2 ⟨(w, w'), mem_product.2 ⟨hw,
          mem_filter.2 ⟨mem_placed.2 h2, h4⟩⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩))
        linear_combination heq
      intro w w' hww h
      by_cases h0 : c w i = c w' i
      · have h1 : In A (c w - c w') := insert_in h (by simp [h0])
        have h2 := hS.inj w w' hww h1
        rw [val_update hti, val_update hti, h0]
        exact fun h' => h2 (add_left_cancel h')
      by_cases h1 : In A (c w) <;> by_cases h2 : In A (c w')
      · exact absurd ((h1 i hi).trans (h2 i hi).symm) h0
      · exact (mixed w' w h.symm h2 h1).symm
      · exact mixed w w' h h1 h2
      · intro heq
        rw [val_update hti, val_update hti] at heq
        refine hzX (mem_union_left _ (mem_biUnion.2 ⟨(w, w'), mem_filter.2 ⟨mem_univ _, h, h0, h1, h2⟩,
          mem_filter.2 ⟨mem_univ _, ?_⟩⟩))
        push_cast; linear_combination heq
  -- averaging over `F`
  let D := dec d (insert i A) \ dec d A
  have hD : #D + #(dec d A) = #(dec d (insert i A)) :=
    Finset.card_sdiff_add_card_eq_card fun δ hδ =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hδ).2.mono (subset_insert _ _)⟩
  let nw : ZMod N → Finset Δ := fun z => D.filter fun δ => val (Function.update t i z) (d δ) = 0
  have hsum : ∑ z ∈ F, #(nw z) ≤ 24 * #D := by
    calc ∑ z ∈ F, #(nw z) ≤ ∑ z, #(nw z) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ δ ∈ D, #(univ.filter fun z => val (Function.update t i z) (d δ) = 0) := by
          simp only [nw, Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ _δ ∈ D, 24 := by
          refine Finset.sum_le_sum fun δ hδ => ?_
          obtain ⟨h1, h2⟩ := mem_sdiff.1 hδ
          have h3 : d δ i ≠ 0 := fun h0 => h2 (mem_filter.2 ⟨mem_univ _,
            insert_in (mem_filter.1 h1).2 h0⟩)
          refine le_trans (Finset.card_le_card ?_) ((card_int_mul_eq (N := N) h3
            (-val t (d δ))).trans ?_)
          · intro z hz
            have hz' := (mem_filter.1 hz).2
            rw [val_update hti] at hz'
            exact mem_filter.2 ⟨mem_univ _, by linear_combination hz'⟩
          · have := abs_le.1 (hd δ i); omega
      _ = 24 * #D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hFne : F.Nonempty := Finset.card_pos.1 (by exact_mod_cast ha.trans_le hF)
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image F (fun z => #(nw z)) hFne
  have hz2 : a * #(nw z) ≤ 24 * #D := by
    have h1 : #F * #(nw z) ≤ 24 * #D := by
      refine le_trans ?_ hsum
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hmin
    have h2 : (#F : ℝ) * #(nw z) ≤ 24 * #D := by exact_mod_cast h1
    have h3 : a * #(nw z) ≤ #F * #(nw z) := by gcongr
    linarith
  refine ⟨z, (hgood z hz).1, (hgood z hz).2, ?_⟩
  have hsub : coll d (insert i A) (Function.update t i z) ⊆ coll d A t ∪ nw z := by
    intro δ hδ
    obtain ⟨h1, h2⟩ := mem_filter.1 hδ
    by_cases h3 : δ ∈ dec d A
    · refine mem_union_left _ (mem_filter.2 ⟨h3, ?_⟩)
      rwa [val_update_of_eq z ((mem_filter.1 h3).2 i hi)] at h2
    · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h1, h3⟩, h2⟩)
  have h1 : (#(coll d (insert i A) (Function.update t i z)) : ℝ) ≤ #(coll d A t) + #(nw z) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (#D : ℝ) + #(dec d A) = #(dec d (insert i A)) := by exact_mod_cast hD
  have h3 := mul_le_mul_of_nonneg_left h1 ha.le
  linarith

end CubeTiling
