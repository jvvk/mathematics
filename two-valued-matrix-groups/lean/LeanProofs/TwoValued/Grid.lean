import LeanProofs.TwoValued.Basic
import LeanProofs.TwoValued.Cross

/-!
# The grid case

The columns of the identity form a cross in a `(p+1) × (p+1)` grid of vectors, possibly together with further
columns fixed by the whole group. Then every row of the group is a row of `E`, or every column of the group is a
column of `E`.
-/

open Matrix

namespace TwoValued

variable {G : Type*} [Group G] {n p : ℕ} {φ : G → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}

/-- The grid vector with high entries at `U r.1` and `V r.2`. -/
noncomputable def D (a b : ℝ) (U V : Fin (p + 1) → Fin n) (r : Fin (p + 1) × Fin (p + 1)) : Fin n → ℝ :=
  fun m ↦ if m = U r.1 ∨ m = V r.2 then b else a

/-- The data of the grid case. -/
structure Layout (φ : G → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) (U V : Fin (p + 1) → Fin n) : Prop where
  Uinj : Function.Injective U
  Vinj : Function.Injective V
  disj : ∀ i j, U i ≠ V j
  col : ∀ x : I p, (φ 1).col (Sum.elim U V x) = D a b U V (cen x)
  grid : ∀ g (x : I p), ∃ r, (φ g).col (Sum.elim U V x) = D a b U V r
  count : ∀ g (y : I p), (Finset.univ.filter fun x : I p ↦
    Outer x ∧ φ g (Sum.elim U V y) (Sum.elim U V x) = b).card = if φ g (Sum.elim U V y) (U 0) = b then p else 1
  other : ∀ m, (∀ x : I p, Sum.elim U V x ≠ m) →
    (φ 1).col m = (φ 1).col (U 0) ∨ (∀ g, (φ g).col m = (φ 1).col m) ∧ ∀ y : I p, φ 1 (Sum.elim U V y) m = a

namespace Layout

variable {U V : Fin (p + 1) → Fin n}

theorem D_U (l : Layout φ a b U V) (r : Fin (p + 1) × Fin (p + 1)) (t : Fin (p + 1)) :
    D a b U V r (U t) = if r.1 = t then b else a := by
  have : (U t = U r.1 ∨ U t = V r.2) ↔ r.1 = t :=
    ⟨fun h ↦ (l.Uinj (h.resolve_right (l.disj _ _))).symm, fun h ↦ Or.inl (by rw [h])⟩
  simp only [D, this]

theorem D_V (l : Layout φ a b U V) (r : Fin (p + 1) × Fin (p + 1)) (t : Fin (p + 1)) :
    D a b U V r (V t) = if r.2 = t then b else a := by
  have : (V t = U r.1 ∨ V t = V r.2) ↔ r.2 = t :=
    ⟨fun h ↦ (l.Vinj (h.resolve_left (l.disj _ _).symm)).symm, fun h ↦ Or.inr (by rw [h])⟩
  simp only [D, this]

theorem D_injective (l : Layout φ a b U V) (hab : a ≠ b) : Function.Injective (D a b U V) := by
  intro r s h
  have h1 := congrFun h (U s.1)
  have h2 := congrFun h (V s.2)
  rw [l.D_U, l.D_U, ite_eq_left (rfl : s.1 = s.1)] at h1
  rw [l.D_V, l.D_V, ite_eq_left (rfl : s.2 = s.2)] at h2
  refine Prod.ext ?_ ?_
  · by_contra hne; rw [ite_eq_right hne] at h1; exact hab h1
  · by_contra hne; rw [ite_eq_right hne] at h2; exact hab h2

/-- **Grid dichotomy.** -/
theorem dichotomy (l : Layout φ a b U V) (h : IsTwoValued φ a b) (hab : a ≠ b) :
    (∀ g i, ∃ k, (φ g).row i = (φ 1).row k) ∨
      ∀ g (x : I p), ∃ k, (φ g).col (Sum.elim U V x) = (φ 1).col k := by
  classical
  choose q hq using l.grid
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hb : ∀ (P : Prop) [Decidable P], ((if P then b else a) = b ↔ P) := by
    intro P _; by_cases hP : P <;> simp [hP, hab]
  have entU : ∀ g x t, φ g (U t) (Sum.elim U V x) = if (q g x).1 = t then b else a := fun g x t ↦ by
    rw [← l.D_U, ← hq]; rfl
  have entV : ∀ g x t, φ g (V t) (Sum.elim U V x) = if (q g x).2 = t then b else a := fun g x t ↦ by
    rw [← l.D_V, ← hq]; rfl
  have act : ∀ g x, φ g *ᵥ D a b U V (cen x) = D a b U V (q g x) := fun g x ↦ by
    rw [← l.col, h.mulVec_col, mul_one, hq]
  have dup : ∀ m, (φ 1).col m = (φ 1).col (U 0) → ∀ g i, φ g i m = φ g i (Sum.elim U V (Sum.inl 0)) := by
    intro m hm g i
    have := congrArg (fun y ↦ (φ g *ᵥ y) i) hm
    simp only [h.mulVec_col, mul_one] at this
    exact this
  have hImg : ∀ g, Img (q g) := by
    intro g
    refine ⟨?_, fun t ↦ ?_, fun t ↦ ?_, fun x hx e ↦ ?_⟩
    · apply l.D_injective hab
      rw [← act, ← act]; rfl
    · have := l.count g (Sum.inl t)
      simp only [Sum.elim_inl, entU, hb] at this
      rw [this]
      have e : φ g (U t) (U 0) = b ↔ (q g (Sum.inl 0)).1 = t := by
        have := entU g (Sum.inl 0) t
        simp only [Sum.elim_inl] at this
        rw [this, hb]
      simp only [e]
    · have := l.count g (Sum.inr t)
      simp only [Sum.elim_inr, entV, hb] at this
      rw [this]
      have e : φ g (V t) (U 0) = b ↔ (q g (Sum.inl 0)).2 = t := by
        have := entV g (Sum.inl 0) t
        simp only [Sum.elim_inl] at this
        rw [this, hb]
      simp only [e]
    · have e1 := act g x
      rw [e, ← act g (Sum.inl 0)] at e1
      have e2 := congrArg (fun y ↦ φ g⁻¹ *ᵥ y) e1
      simp only [← l.col, h.mulVec_col, mul_one, inv_mul_cancel] at e2
      rw [l.col, l.col] at e2
      have := l.D_injective hab e2
      rcases x with i | j <;> simp [cen] at this <;> simp [Outer, this] at hx
  have key : ∀ (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S],
      (if P then b else a) = (if R then b else a) + (if S then b else a) - (if Q then b else a) →
      (if P then (1 : ℤ) else 0) + (if Q then 1 else 0) = (if R then 1 else 0) + (if S then 1 else 0) := by
    intro P Q R S _ _ _ _ e
    by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;>
      simp only [hP, hQ, hR, hS, ite_true, ite_false] at e ⊢ <;> first | rfl | exact absurd (by linarith) hba
  have hlin : ∀ g k x, D a b U V (q (g * k) x)
      = D a b U V (q g (Sum.inl (q k x).1)) + D a b U V (q g (Sum.inr (q k x).2))
        - D a b U V (q g (Sum.inl 0)) := by
    intro g k x
    have hsplit : D a b U V (q k x) = D a b U V (cen (Sum.inl (q k x).1)) + D a b U V (cen (Sum.inr (q k x).2))
        - D a b U V (cen (Sum.inl 0)) := by
      funext m
      simp only [Pi.add_apply, Pi.sub_apply, cen, Sum.elim_inl, Sum.elim_inr]
      by_cases hU : ∃ t, m = U t
      · obtain ⟨t, rfl⟩ := hU
        simp only [l.D_U]; ring
      · by_cases hV : ∃ t, m = V t
        · obtain ⟨t, rfl⟩ := hV
          simp only [l.D_V]; ring
        · push Not at hU hV
          simp [D, hU, hV]
    rw [← act g, ← act g, ← act g, ← Matrix.mulVec_add, ← Matrix.mulVec_sub, ← hsplit, ← hq k x, h.mulVec_col, hq]
  have hcross := cross_dichotomy q hImg fun g k x ↦ ⟨q (g * k) x, fun t ↦ ?_, fun t ↦ ?_⟩
  rotate_left
  · have := congrFun (hlin g k x) (U t)
    simp only [Pi.add_apply, Pi.sub_apply, l.D_U] at this
    exact key _ _ _ _ this
  · have := congrFun (hlin g k x) (V t)
    simp only [Pi.add_apply, Pi.sub_apply, l.D_V] at this
    exact key _ _ _ _ this
  rcases hcross with hgood | hcen
  · left
    intro g i
    have hE : ∀ y x : I p, φ 1 (Sum.elim U V y) (Sum.elim U V x) = b ↔ Hit y x := by
      intro y x
      have := congrFun (l.col x) (Sum.elim U V y)
      rw [Matrix.col_apply] at this
      rw [this]
      rcases y with t | t
      · simp only [Sum.elim_inl, l.D_U, hb, Hit]
      · simp only [Sum.elim_inr, l.D_V, hb, Hit]
    have fin : ∀ y y' : I p, (∀ x, φ g (Sum.elim U V y') (Sum.elim U V x) = b ↔ Hit y x) →
        (φ g).row (Sum.elim U V y') = (φ 1).row (Sum.elim U V y) := by
      intro y y' hy
      funext m
      change φ g _ m = φ 1 _ m
      have main : ∀ x : I p, φ g (Sum.elim U V y') (Sum.elim U V x) = φ 1 (Sum.elim U V y) (Sum.elim U V x) := by
        intro x
        have := (hy x).trans (hE y x).symm
        rcases h.val g (Sum.elim U V y') (Sum.elim U V x) with e1 | e1 <;>
          rcases h.val 1 (Sum.elim U V y) (Sum.elim U V x) with e2 | e2 <;> rw [e1, e2] at this ⊢
        · exact this.2 rfl
        · exact (this.1 rfl).symm
      by_cases hm : ∃ x : I p, Sum.elim U V x = m
      · obtain ⟨x, rfl⟩ := hm
        exact main x
      · push Not at hm
        rcases l.other m hm with o | ⟨o1, o2⟩
        · rw [dup m o, dup m o]; exact main _
        have := congrFun (o1 g) (Sum.elim U V y')
        rw [Matrix.col_apply, Matrix.col_apply] at this
        rw [this, o2, o2]
    by_cases hi : ∃ y : I p, Sum.elim U V y = i
    · obtain ⟨y', rfl⟩ := hi
      rcases y' with t | t
      · obtain ⟨y, hy⟩ := (hImg g).exists_row (hgood g) t
        exact ⟨_, fin y (Sum.inl t) fun x ↦ by rw [Sum.elim_inl, entU, hb]; exact hy x⟩
      · obtain ⟨y, hy⟩ := (hImg g).swap.exists_row ((hImg g).good_swap (hgood g)) t
        exact ⟨_, fin y (Sum.inr t) fun x ↦ by rw [Sum.elim_inr, entV, hb]; exact hy x⟩
    · push Not at hi
      have low : ∀ r, D a b U V r i = a := fun r ↦ by
        have h1 := hi (Sum.inl r.1)
        have h2 := hi (Sum.inr r.2)
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
        simp [D, h1.symm, h2.symm]
      refine ⟨i, funext fun m ↦ ?_⟩
      change φ g i m = φ 1 i m
      have main : ∀ x : I p, φ g i (Sum.elim U V x) = φ 1 i (Sum.elim U V x) := by
        intro x
        have e1 := congrFun (hq g x) i
        have e2 := congrFun (l.col x) i
        rw [Matrix.col_apply, low] at e1 e2
        rw [e1, e2]
      by_cases hm : ∃ x : I p, Sum.elim U V x = m
      · obtain ⟨x, rfl⟩ := hm
        exact main x
      · push Not at hm
        rcases l.other m hm with o | ⟨o1, -⟩
        · rw [dup m o, dup m o]; exact main _
        · exact congrFun (o1 g) i
  · right
    intro g x
    rcases hcen g x with h0 | h0
    · refine ⟨Sum.elim U V (Sum.inr (q g x).2), ?_⟩
      rw [hq, l.col]; congr 1; exact Prod.ext h0 rfl
    · refine ⟨Sum.elim U V (Sum.inl (q g x).1), ?_⟩
      rw [hq, l.col]; congr 1; exact Prod.ext rfl h0

theorem embeds (l : Layout φ a b U V) (h : IsTwoValued φ a b) (hab : a ≠ b) : EmbedsInSym G n := by
  have hr : ∀ f : Fin n → (Fin n → ℝ), (Set.range f).ncard ≤ n := fun f ↦ by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  rcases l.dichotomy h hab with hd | hd
  · refine h.embeds_of_rows ((Set.ncard_le_ncard ?_ (Set.finite_range (φ 1).row)).trans (hr _))
    rintro _ ⟨g, i, rfl⟩
    obtain ⟨k, hk⟩ := hd g i
    exact ⟨k, hk.symm⟩
  · refine h.embeds_of_cols ((Set.ncard_le_ncard ?_ (Set.finite_range (φ 1).col)).trans (hr _))
    rintro _ ⟨g, m, rfl⟩
    by_cases hm : ∃ x : I p, Sum.elim U V x = m
    · obtain ⟨x, rfl⟩ := hm
      obtain ⟨k, hk⟩ := hd g x
      exact ⟨k, hk.symm⟩
    · push Not at hm
      rcases l.other m hm with o | ⟨o1, -⟩
      · obtain ⟨k, hk⟩ := hd g (Sum.inl 0)
        refine ⟨k, hk.symm.trans ?_⟩
        have := congrArg (fun y ↦ φ g *ᵥ y) o
        simp only [h.mulVec_col, mul_one] at this
        exact this.symm
      · exact ⟨m, (o1 g).symm⟩

end Layout

end TwoValued
