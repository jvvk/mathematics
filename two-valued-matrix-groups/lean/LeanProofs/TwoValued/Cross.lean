import Mathlib

/-!
# Crosses in a square grid

The combinatorial core of the grid case, for a `(p+1) × (p+1)` grid. The index type `I p` lists the columns of the
identity: `inl i` stands for the grid point `(i, 0)` and `inr j` for `(0, j)`, so that `inl 0` and `inr 0` are both
the centre. Each group element sends this cross to another cross. Either every element respects the two lines of
the cross, or every element fixes the centre.
-/

namespace TwoValued

/-- Labels of the columns of the identity in the grid case. -/
abbrev I (p : ℕ) := Fin (p + 1) ⊕ Fin (p + 1)

variable {p : ℕ}

/-- The label is not one of the two names of the centre. -/
def Outer (x : I p) : Prop := x ≠ Sum.inl 0 ∧ x ≠ Sum.inr 0

instance : DecidablePred (Outer (p := p)) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem card_outer : (Finset.univ.filter fun x : I p ↦ Outer x).card = 2 * p := by
  have : (Finset.univ.filter fun x : I p ↦ Outer x) = Finset.univ \ {Sum.inl 0, Sum.inr 0} := by
    ext x; rw [Finset.mem_filter]; simp [Outer]
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair (by simp)]
  simp; omega

/-- The shape of the image of the cross: the centre keeps its two names, `p` outer points share its first index, `p`
share its second index, every other index is taken once. -/
structure Img (q : I p → Fin (p + 1) × Fin (p + 1)) : Prop where
  centre : q (Sum.inr 0) = q (Sum.inl 0)
  c1 : ∀ t, (Finset.univ.filter fun x ↦ Outer x ∧ (q x).1 = t).card = if (q (Sum.inl 0)).1 = t then p else 1
  c2 : ∀ t, (Finset.univ.filter fun x ↦ Outer x ∧ (q x).2 = t).card = if (q (Sum.inl 0)).2 = t then p else 1
  ne : ∀ x, Outer x → q x ≠ q (Sum.inl 0)

namespace Img

variable {q : I p → Fin (p + 1) × Fin (p + 1)}

/-- Exchanging the two grid indices of the images. -/
theorem swap (h : Img q) : Img (fun x ↦ (q x).swap) where
  centre := by simp only [h.centre]
  c1 := h.c2
  c2 := h.c1
  ne x hx e := h.ne x hx (Prod.swap_injective e)

/-- Each outer point keeps exactly one of the two indices of the centre. -/
theorem xor (h : Img q) (x : I p) (hx : Outer x) :
    (q x).1 = (q (Sum.inl 0)).1 ↔ (q x).2 ≠ (q (Sum.inl 0)).2 := by
  constructor
  · intro h1 h2; exact h.ne x hx (Prod.ext h1 h2)
  · intro h2
    by_contra h1
    have a1 := h.c1 (q (Sum.inl 0)).1
    have a2 := h.c2 (q (Sum.inl 0)).2
    rw [ite_eq_left rfl] at a1 a2
    set A := Finset.univ.filter fun x ↦ Outer x ∧ (q x).1 = (q (Sum.inl 0)).1 with hA
    set B := Finset.univ.filter fun x ↦ Outer x ∧ (q x).2 = (q (Sum.inl 0)).2 with hB
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro y y1 y2
      simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at y1 y2
      exact h.ne y y1.1 (Prod.ext y1.2 y2.2)
    have hsub : insert x (A ∪ B) ⊆ Finset.univ.filter fun x : I p ↦ Outer x := by
      intro y hy
      simp only [hA, hB, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy ⊢
      rcases hy with rfl | hy | hy
      · exact hx
      · exact hy.1
      · exact hy.1
    have hc := Finset.card_le_card hsub
    rw [card_outer, Finset.card_insert_of_notMem (by simp [hA, hB, h1, h2]), Finset.card_union_of_disjoint hd,
      a1, a2] at hc
    omega

/-- The whole grid line with the first index of the centre consists of images. -/
theorem line (h : Img q) (t : Fin (p + 1)) : ∃ x, (q x).1 = (q (Sum.inl 0)).1 ∧ (q x).2 = t := by
  by_cases ht : (q (Sum.inl 0)).2 = t
  · exact ⟨_, rfl, ht⟩
  · have c := h.c2 t
    rw [ite_eq_right ht] at c
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [c]; exact one_pos)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨x, (h.xor x hx.1).2 (by rw [hx.2]; exact Ne.symm ht), hx.2⟩

/-- If the points `inl i` do not all behave alike, both types occur on both lines of the cross. -/
theorem split (h : Img q) {i1 i2 : Fin (p + 1)} (h1 : i1 ≠ 0) (h2 : i2 ≠ 0)
    (f1 : (q (Sum.inl i1)).1 = (q (Sum.inl 0)).1) (f2 : (q (Sum.inl i2)).1 ≠ (q (Sum.inl 0)).1) :
    (∃ j, j ≠ 0 ∧ (q (Sum.inr j)).1 = (q (Sum.inl 0)).1) ∧
      ∃ j, j ≠ 0 ∧ (q (Sum.inr j)).1 ≠ (q (Sum.inl 0)).1 := by
  have a1 := h.c1 (q (Sum.inl 0)).1
  rw [ite_eq_left rfl] at a1
  set A := Finset.univ.filter fun x ↦ Outer x ∧ (q x).1 = (q (Sum.inl 0)).1 with hA
  have hcard : ((Finset.univ : Finset (Fin (p + 1))).erase 0).card = p := by simp
  constructor
  · by_contra hno
    push Not at hno
    have hsub : A ⊆ (((Finset.univ : Finset (Fin (p + 1))).erase 0).erase i2).image Sum.inl := by
      intro x hx
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with i | j
      · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨i, ⟨?_, ?_⟩, rfl⟩
        · rintro rfl; exact f2 hx.2
        · rintro rfl; exact hx.1.1 rfl
      · exact absurd hx.2 (hno j (by rintro rfl; exact hx.1.2 rfl))
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (by simp [h2]), hcard, a1] at hc
    have : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact absurd (Fin.ext (by omega)) h1
      · exact hp
    omega
  · by_contra hno
    push Not at hno
    have hsub : insert (Sum.inl i1) (((Finset.univ : Finset (Fin (p + 1))).erase 0).image Sum.inr) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · exact ⟨⟨by simpa using h1, by simp⟩, f1⟩
      · exact ⟨⟨by simp, by simpa using hj⟩, hno j hj⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Sum.inr_injective, hcard,
      a1] at hc
    omega

end Img

/-- The grid point given by each label of the cross. -/
def cen : I p → Fin (p + 1) × Fin (p + 1) := Sum.elim (fun i ↦ (i, 0)) (fun j ↦ (0, j))

/-- The coordinate with label `y` is one of the two coordinates marked by the column with label `x`. -/
def Hit : I p → I p → Prop
  | Sum.inl i, x => (cen x).1 = i
  | Sum.inr j, x => (cen x).2 = j

/-- `q` maps the two lines of the cross to lines. -/
def Good (q : I p → Fin (p + 1) × Fin (p + 1)) : Prop :=
  (∀ i, i ≠ 0 → (q (Sum.inl i)).1 = (q (Sum.inl 0)).1) ∨ ∀ i, i ≠ 0 → (q (Sum.inl i)).1 ≠ (q (Sum.inl 0)).1

theorem hit_iff {y : I p} (hy : Outer y) (x : I p) : Hit y x ↔ x = y := by
  rcases y with i | j <;> rcases x with k | l <;> simp [Outer] at hy <;> simp [Hit, cen, Ne.symm hy]

namespace Img

variable {q : I p → Fin (p + 1) × Fin (p + 1)}

theorem good_swap (h : Img q) (hg : Good q) : Good (fun x ↦ (q x).swap) := by
  rcases hg with hg | hg
  · right; intro i hi
    exact (h.xor (Sum.inl i) ⟨by simpa using hi, by simp⟩).1 (hg i hi)
  · left; intro i hi
    have := h.xor (Sum.inl i) ⟨by simpa using hi, by simp⟩
    have := hg i hi
    simp only [Prod.fst_swap]; tauto

/-- When the lines are respected, every coordinate of the image reads like a coordinate of the identity. -/
theorem exists_row (h : Img q) (hg : Good q) (t : Fin (p + 1)) : ∃ y, ∀ x, (q x).1 = t ↔ Hit y x := by
  by_cases ht : (q (Sum.inl 0)).1 = t
  · subst ht
    have a1 := h.c1 (q (Sum.inl 0)).1
    rw [ite_eq_left rfl] at a1
    set A := Finset.univ.filter fun x ↦ Outer x ∧ (q x).1 = (q (Sum.inl 0)).1 with hA
    have hcard : ((Finset.univ : Finset (Fin (p + 1))).erase 0).card = p := by simp
    rcases hg with hg | hg
    · have e : ((Finset.univ : Finset (Fin (p + 1))).erase 0).image Sum.inl = A := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨by simpa using hi, by simp⟩, hg i hi⟩
        · rw [a1, Finset.card_image_of_injective _ Sum.inl_injective, hcard]
      refine ⟨Sum.inr 0, fun x ↦ ?_⟩
      rcases x with i | j
      · simp only [Hit, cen, Sum.elim_inl, iff_true]
        by_cases hi : i = 0
        · rw [hi]
        · exact hg i hi
      · simp only [Hit, cen, Sum.elim_inr]
        constructor
        · intro hj
          by_contra hj0
          have : (Sum.inr j : I p) ∈ A := by
            simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨by simp, by simpa using hj0⟩, hj⟩
          rw [← e] at this; simp at this
        · rintro rfl; rw [h.centre]
    · have hsub : A ⊆ ((Finset.univ : Finset (Fin (p + 1))).erase 0).image Sum.inr := by
        intro x hx
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases x with i | j
        · exact absurd hx.2 (hg i (by rintro rfl; exact hx.1.1 rfl))
        · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨j, by rintro rfl; exact hx.1.2 rfl, rfl⟩
      have e := Finset.eq_of_subset_of_card_le hsub
        (by rw [a1, Finset.card_image_of_injective _ Sum.inr_injective, hcard])
      refine ⟨Sum.inl 0, fun x ↦ ?_⟩
      rcases x with i | j
      · simp only [Hit, cen, Sum.elim_inl]
        constructor
        · intro hi; by_contra hi0; exact hg i hi0 hi
        · rintro rfl; rfl
      · simp only [Hit, cen, Sum.elim_inr, iff_true]
        by_cases hj : j = 0
        · rw [hj, h.centre]
        · have : (Sum.inr j : I p) ∈ A := by
            rw [e]; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨j, hj, rfl⟩
          simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this.2
  · have c := h.c1 t
    rw [ite_eq_right ht, Finset.card_eq_one] at c
    obtain ⟨y, hy⟩ := c
    have hmem : ∀ x, (Outer x ∧ (q x).1 = t) ↔ x = y := fun x ↦ by
      have := Finset.ext_iff.1 hy x
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using this
    have hyo := ((hmem y).2 rfl).1
    refine ⟨y, fun x ↦ ?_⟩
    rw [hit_iff hyo, ← hmem x]
    refine ⟨fun e ↦ ⟨⟨?_, ?_⟩, e⟩, fun e ↦ e.2⟩
    · rintro rfl; exact ht e
    · rintro rfl; rw [h.centre] at e; exact ht e

end Img

/-- **Cross dichotomy.** Suppose each `g` sends the cross to a cross and the images of the grid points that occur are
given by linearity. Then every `g` maps the two lines of the cross to lines, or every image lies on the
original cross. -/
theorem cross_dichotomy {Γ : Type*} (q : Γ → I p → Fin (p + 1) × Fin (p + 1)) (hq : ∀ g, Img (q g))
    (hlin : ∀ g k x, ∃ y : Fin (p + 1) × Fin (p + 1),
      (∀ t, (if y.1 = t then (1 : ℤ) else 0) + (if (q g (Sum.inl 0)).1 = t then 1 else 0)
        = (if (q g (Sum.inl (q k x).1)).1 = t then 1 else 0) + (if (q g (Sum.inr (q k x).2)).1 = t then 1 else 0)) ∧
      (∀ t, (if y.2 = t then (1 : ℤ) else 0) + (if (q g (Sum.inl 0)).2 = t then 1 else 0)
        = (if (q g (Sum.inl (q k x).1)).2 = t then 1 else 0)
          + (if (q g (Sum.inr (q k x).2)).2 = t then 1 else 0))) :
    (∀ g, Good (q g)) ∨ ∀ k x, (q k x).1 = 0 ∨ (q k x).2 = 0 := by
  have hP : ∀ g k x, (q k x).1 ≠ 0 → (q k x).2 ≠ 0 →
      ((q g (Sum.inl (q k x).1)).1 = (q g (Sum.inl 0)).1 ↔
        ¬ (q g (Sum.inr (q k x).2)).1 = (q g (Sum.inl 0)).1) := by
    intro g k x n1 n2
    obtain ⟨y, e1, e2⟩ := hlin g k x
    have x1 := (hq g).xor (Sum.inl (q k x).1) ⟨by simpa using n1, by simp⟩
    have x2 := (hq g).xor (Sum.inr (q k x).2) ⟨by simp, by simpa using n2⟩
    have e1 := e1 (q g (Sum.inl 0)).1
    have e2 := e2 (q g (Sum.inl 0)).2
    rw [ite_eq_left (rfl : (q g (Sum.inl 0)).1 = _)] at e1
    rw [ite_eq_left (rfl : (q g (Sum.inl 0)).2 = _)] at e2
    by_cases f1 : (q g (Sum.inl (q k x).1)).1 = (q g (Sum.inl 0)).1 <;>
      by_cases f2 : (q g (Sum.inr (q k x).2)).1 = (q g (Sum.inl 0)).1
    · rw [ite_eq_right (x1.1 f1), ite_eq_right (x2.1 f2)] at e2
      split_ifs at e2 <;> omega
    · simp [f1, f2]
    · simp [f1, f2]
    · rw [ite_eq_right f1, ite_eq_right f2] at e1
      split_ifs at e1 <;> omega
  by_cases hgood : ∀ g, Good (q g)
  · exact Or.inl hgood
  right
  simp only [Good] at hgood
  push Not at hgood
  obtain ⟨g, ⟨i2, hi2, f2⟩, ⟨i1, hi1, f1⟩⟩ := hgood
  obtain ⟨⟨j1, hj1, g1⟩, ⟨j2, hj2, g2⟩⟩ := (hq g).split hi1 hi2 f1 f2
  intro k
  have z1 : (q k (Sum.inl 0)).1 = 0 := by
    by_contra hz
    by_cases hc : (q g (Sum.inl (q k (Sum.inl 0)).1)).1 = (q g (Sum.inl 0)).1
    · obtain ⟨x, x1, x2⟩ := (hq k).line j1
      have := hP g k x (by rw [x1]; exact hz) (by rw [x2]; exact hj1)
      rw [x1, x2] at this; tauto
    · obtain ⟨x, x1, x2⟩ := (hq k).line j2
      have := hP g k x (by rw [x1]; exact hz) (by rw [x2]; exact hj2)
      rw [x1, x2] at this; tauto
  have z2 : (q k (Sum.inl 0)).2 = 0 := by
    by_contra hz
    by_cases hc : (q g (Sum.inr (q k (Sum.inl 0)).2)).1 = (q g (Sum.inl 0)).1
    · obtain ⟨x, x1, x2⟩ := (hq k).swap.line i1
      simp only [Prod.fst_swap, Prod.snd_swap] at x1 x2
      have := hP g k x (by rw [x2]; exact hi1) (by rw [x1]; exact hz)
      rw [x1, x2] at this; tauto
    · obtain ⟨x, x1, x2⟩ := (hq k).swap.line i2
      simp only [Prod.fst_swap, Prod.snd_swap] at x1 x2
      have := hP g k x (by rw [x2]; exact hi2) (by rw [x1]; exact hz)
      rw [x1, x2] at this; tauto
  intro x
  by_cases hx : Outer x
  · have := (hq k).xor x hx
    rw [z1, z2] at this; tauto
  · left
    simp only [Outer, not_and_or, not_not] at hx
    rcases hx with rfl | rfl
    · exact z1
    · rw [(hq k).centre]; exact z1

end TwoValued
