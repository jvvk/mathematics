import Mathlib

/-!
# Groups of two-valued matrices: definitions and faithful actions

A group `G` is given by a multiplicative injective map `φ` into real `n × n` matrices whose entries all lie in
`{a, b}`. The identity `φ 1` is an idempotent, not necessarily the identity matrix.
-/

open Matrix

namespace TwoValued

variable {G : Type*} [Group G] {n : ℕ}

/-- `φ` presents `G` as a group of real `n × n` matrices all of whose entries are `a` or `b`. -/
structure IsTwoValued (φ : G → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) : Prop where
  mul : ∀ g h, φ (g * h) = φ g * φ h
  inj : Function.Injective φ
  val : ∀ g i j, φ g i j = a ∨ φ g i j = b

/-- `G` is isomorphic to a subgroup of the symmetric group on `n` letters. -/
def EmbedsInSym (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∃ f : G →* Equiv.Perm (Fin n), Function.Injective f

variable {φ : G → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}

namespace IsTwoValued

theorem symm (h : IsTwoValued φ a b) : IsTwoValued φ b a := ⟨h.mul, h.inj, fun g i j ↦ (h.val g i j).symm⟩

theorem one_mul' (h : IsTwoValued φ a b) (g : G) : φ 1 * φ g = φ g := by rw [← h.mul, one_mul]

theorem mul_one' (h : IsTwoValued φ a b) (g : G) : φ g * φ 1 = φ g := by rw [← h.mul, mul_one]

/-- The contragredient presentation: rows and columns change places. -/
theorem transpose (h : IsTwoValued φ a b) : IsTwoValued (fun g ↦ (φ g⁻¹)ᵀ) a b where
  mul g k := by rw [_root_.mul_inv_rev, h.mul, Matrix.transpose_mul]
  inj g k e := inv_injective (h.inj (Matrix.transpose_injective e))
  val g i j := h.val g⁻¹ j i

/-- Relabelling the coordinates. -/
theorem reindex (h : IsTwoValued φ a b) (e : Equiv.Perm (Fin n)) :
    IsTwoValued (fun g ↦ (φ g).submatrix e e) a b where
  mul g k := by simp only [h.mul, Matrix.submatrix_mul_equiv]
  inj g k hgk := by
    apply h.inj
    ext i j
    simpa using congrFun (congrFun hgk (e.symm i)) (e.symm j)
  val g i j := h.val g _ _

theorem finite (h : IsTwoValued φ a b) : Finite G := by
  let F : G → (Fin n → Fin n → ({a, b} : Set ℝ)) := fun g i j ↦ ⟨φ g i j, by simpa using h.val g i j⟩
  refine Finite.of_injective F fun g k e ↦ h.inj ?_
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun e i) j)

/-- A finite set of at most `n` vectors permuted faithfully by the group gives an embedding in `S_n`. -/
theorem embeds_of_set (h : IsTwoValued φ a b) (Y : Set (Fin n → ℝ)) (hf : Y.Finite) (hc : Y.ncard ≤ n)
    (hm : ∀ g, ∀ y ∈ Y, φ g *ᵥ y ∈ Y) (h1 : ∀ y ∈ Y, φ 1 *ᵥ y = y)
    (hfaith : ∀ g, (∀ y ∈ Y, φ g *ᵥ y = y) → g = 1) : EmbedsInSym G n := by
  let _ : MulAction G Y :=
    { smul := fun g y ↦ ⟨φ g *ᵥ y.1, hm g _ y.2⟩
      one_smul := fun y ↦ Subtype.ext (h1 _ y.2)
      mul_smul := fun g k y ↦ Subtype.ext (by
        change φ (g * k) *ᵥ y.1 = φ g *ᵥ (φ k *ᵥ y.1)
        rw [h.mul, Matrix.mulVec_mulVec]) }
  have := hf.fintype
  have hcard : Fintype.card Y ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hc
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨(Equiv.Perm.viaEmbeddingHom ι).comp (MulAction.toPermHom G Y), ?_⟩
  refine (Equiv.Perm.viaEmbeddingHom_injective ι).comp ((injective_iff_map_eq_one _).2 fun g hg ↦ ?_)
  refine hfaith g fun y hy ↦ ?_
  have := congrArg (fun p : Equiv.Perm Y ↦ (p ⟨y, hy⟩).1) hg
  exact this

/-- All columns occurring in the group. -/
def cols (φ : G → Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) := {y | ∃ g j, y = (φ g).col j}

/-- All rows occurring in the group. -/
def rows (φ : G → Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) := {y | ∃ g i, y = (φ g).row i}

theorem mulVec_col (h : IsTwoValued φ a b) (g k : G) (j : Fin n) :
    φ g *ᵥ (φ k).col j = (φ (g * k)).col j := by
  rw [h.mul]; ext i; simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]

theorem finite_cols (h : IsTwoValued φ a b) : (cols φ).Finite := by
  have := h.finite
  refine (Set.finite_range fun p : G × Fin n ↦ (φ p.1).col p.2).subset ?_
  rintro _ ⟨g, j, rfl⟩
  exact ⟨(g, j), rfl⟩

/-- At most `n` distinct columns in the whole group: `G` embeds in `S_n`. -/
theorem embeds_of_cols (h : IsTwoValued φ a b) (hc : (cols φ).ncard ≤ n) : EmbedsInSym G n := by
  refine h.embeds_of_set _ h.finite_cols hc ?_ ?_ ?_
  · rintro g _ ⟨k, j, rfl⟩
    exact ⟨g * k, j, h.mulVec_col g k j⟩
  · rintro _ ⟨k, j, rfl⟩
    rw [h.mulVec_col, one_mul]
  · intro g hg
    apply h.inj
    ext i j
    have := congrFun (hg _ ⟨1, j, rfl⟩) i
    rw [h.mulVec_col, mul_one] at this
    exact this

theorem cols_transpose : cols (fun g ↦ (φ g⁻¹)ᵀ) = rows φ := by
  ext y
  constructor
  · rintro ⟨g, j, rfl⟩; exact ⟨g⁻¹, j, rfl⟩
  · rintro ⟨g, j, rfl⟩; exact ⟨g⁻¹, j, by simp⟩

/-- At most `n` distinct rows in the whole group: `G` embeds in `S_n`. -/
theorem embeds_of_rows (h : IsTwoValued φ a b) (hc : (rows φ).ncard ≤ n) : EmbedsInSym G n :=
  h.transpose.embeds_of_cols (by rwa [cols_transpose])

theorem fix_col (h : IsTwoValued φ a b) {y : Fin n → ℝ} (hy : y ∈ cols φ) : φ 1 *ᵥ y = y := by
  obtain ⟨g, j, rfl⟩ := hy
  rw [h.mulVec_col, one_mul]

theorem val_col (h : IsTwoValued φ a b) {y : Fin n → ℝ} (hy : y ∈ cols φ) (i : Fin n) :
    y i = a ∨ y i = b := by
  obtain ⟨g, j, rfl⟩ := hy
  exact h.val g i j

theorem act_col (h : IsTwoValued φ a b) (g : G) {y : Fin n → ℝ} (hy : y ∈ cols φ) :
    φ g *ᵥ y ∈ cols φ := by
  obtain ⟨k, j, rfl⟩ := hy
  exact ⟨g * k, j, h.mulVec_col g k j⟩

end IsTwoValued

/-! ### Nonnegative values: Flor's theorem in the two-valued case -/

open IsTwoValued in
/-- If both values are nonnegative then `G` embeds in `S_n` (P. Flor, Compositio Math. 21 (1969), Theorem 3).
The group permutes the extreme points of a slice of the cone `im E ∩ ℝⁿ_{≥0}`; the slicing functional is
averaged over the group, so the slice itself is invariant. -/
theorem embeds_of_nonneg (h : IsTwoValued φ a b) (ha : 0 ≤ a) (hb : 0 ≤ b) : EmbedsInSym G n := by
  classical
  have := h.finite
  have := Fintype.ofFinite G
  have hpos : ∀ g i j, 0 ≤ φ g i j := fun g i j ↦ by rcases h.val g i j with e | e <;> rw [e] <;> assumption
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ g : G, ∑ i, (LinearMap.proj i).comp (φ g).mulVecLin
  have hL : ∀ x, L x = ∑ g : G, ∑ i, (φ g *ᵥ x) i := fun x ↦ by simp [L]
  have Linv : ∀ g x, L (φ g *ᵥ x) = L x := by
    intro g x
    rw [hL, hL]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k ↦ ?_
    simp [Matrix.mulVec_mulVec, h.mul]
  have pos_act : ∀ g x, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ (φ g *ᵥ x) i := by
    intro g x hx i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpos g i j) (hx j)
  have Lpos : ∀ x, (∀ i, 0 ≤ x i) → φ 1 *ᵥ x = x → x ≠ 0 → 0 < L x := by
    intro x hx h1 h0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    rw [hL]
    refine Finset.sum_pos' (fun g _ ↦ Finset.sum_nonneg fun i _ ↦ pos_act g x hx i) ⟨1, Finset.mem_univ _, ?_⟩
    rw [h1]
    exact Finset.sum_pos' (fun i _ ↦ hx i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hx i) (Ne.symm hi)⟩
  let K : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ φ 1 *ᵥ x = x ∧ L x = 1}
  let c : Fin n → (Fin n → ℝ) := fun j ↦ (L ((φ 1).col j))⁻¹ • (φ 1).col j
  have col1 : ∀ j, φ 1 *ᵥ (φ 1).col j = (φ 1).col j := fun j ↦ by rw [h.mulVec_col, one_mul]
  have Kconv : Convex ℝ K := by
    rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ s t hs ht hst
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · have := mul_nonneg hs (x1 i); have := mul_nonneg ht (y1 i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, x2, y2]
    · simp [x3, y3, hst]
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ (φ 1).col j ≠ 0
  have cK : ∀ j ∈ J, c j ∈ K := by
    intro j hj
    have hj0 : (φ 1).col j ≠ 0 := by simpa [J] using hj
    have hl := Lpos _ (fun i ↦ hpos 1 i j) (col1 j) hj0
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.2 hl.le) (hpos 1 i j), ?_, ?_⟩
    · simp only [c, Matrix.mulVec_smul, col1]
    · simp only [c, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hl.ne'
  have expand : ∀ x, φ 1 *ᵥ x = x → x = ∑ j ∈ J, x j • (φ 1).col j := by
    intro x hx
    have : x = ∑ j, x j • (φ 1).col j := by
      conv_lhs => rw [← hx]
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    conv_lhs => rw [this]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have : (φ 1).col j = 0 := by simpa [J] using hj
    rw [this, smul_zero]
  have KH : K = convexHull ℝ (c '' (J : Set (Fin n))) := by
    apply Set.Subset.antisymm
    · rintro x ⟨x1, x2, x3⟩
      have hx := expand x x2
      have lp : ∀ j ∈ J, 0 < L ((φ 1).col j) := fun j hj ↦
        Lpos _ (fun i ↦ hpos 1 i j) (col1 j) (by simpa [J] using hj)
      have key : ∑ j ∈ J, (x j * L ((φ 1).col j)) • c j ∈ convexHull ℝ (c '' (J : Set (Fin n))) := by
        refine (convex_convexHull ℝ _).sum_mem (fun j hj ↦ mul_nonneg (x1 j) (lp j hj).le) ?_
          (fun j hj ↦ subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
        rw [← x3]; conv_rhs => rw [hx]
        simp [map_sum]
      convert key using 1
      conv_lhs => rw [hx]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [c, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ (lp j hj).ne', mul_one]
    · refine convexHull_min ?_ Kconv
      rintro _ ⟨j, hj, rfl⟩
      exact cK j hj
  have fin : (c '' (J : Set (Fin n))).Finite := (J.finite_toSet).image c
  let X := K.extremePoints ℝ
  have Xsub : X ⊆ c '' (J : Set (Fin n)) := by
    simp only [X, KH]; exact extremePoints_convexHull_subset
  have hull : convexHull ℝ X = K := by
    have hcomp : IsCompact K := by rw [KH]; exact fin.isCompact_convexHull ℝ
    rw [← closure_convexHull_extremePoints hcomp Kconv]
    exact ((fin.subset Xsub).isClosed_convexHull ℝ).closure_eq.symm
  have actK : ∀ g, ∀ x ∈ K, φ g *ᵥ x ∈ K := by
    rintro g x ⟨x1, x2, x3⟩
    exact ⟨pos_act g x x1, by rw [Matrix.mulVec_mulVec, h.one_mul'], by rw [Linv, x3]⟩
  have back : ∀ g, ∀ x ∈ K, φ g⁻¹ *ᵥ (φ g *ᵥ x) = x := by
    rintro g x ⟨-, x2, -⟩
    rw [Matrix.mulVec_mulVec, ← h.mul, inv_mul_cancel, x2]
  have forth : ∀ g, ∀ x ∈ K, φ g *ᵥ (φ g⁻¹ *ᵥ x) = x := by
    intro g x hx; simpa using back g⁻¹ x hx
  refine h.embeds_of_set X (fin.subset Xsub) ?_ ?_ (fun y hy ↦ hy.1.2.1) ?_
  · calc X.ncard ≤ (c '' (J : Set (Fin n))).ncard := Set.ncard_le_ncard Xsub fin
      _ ≤ (J : Set (Fin n)).ncard := Set.ncard_image_le J.finite_toSet
      _ ≤ n := by rw [Set.ncard_coe_finset]; simpa using Finset.card_le_univ J
  · intro g x hx
    refine ⟨actK g x hx.1, fun y hy z hz ⟨s, t, hs, ht, hst, e⟩ ↦ ?_⟩
    have := hx.2 (actK g⁻¹ y hy) (actK g⁻¹ z hz) ⟨s, t, hs, ht, hst, by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, e, back g x hx.1]⟩
    rw [← this, forth g y hy]
  · intro g hg
    have fixK : ∀ x ∈ K, φ g *ᵥ x = x := by
      intro x hx
      have hcv : Convex ℝ {x | φ g *ᵥ x = x} := by
        intro x hx y hy s t _ _ _
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy]
      rw [← hull] at hx
      exact convexHull_min (fun y hy ↦ hg y hy) hcv hx
    apply h.inj
    ext i j
    have e1 : (φ g).col j = φ g *ᵥ (φ 1).col j := by rw [h.mulVec_col, mul_one]
    have e2 : φ g *ᵥ (φ 1).col j = (φ 1).col j := by
      by_cases hj : (φ 1).col j = 0
      · rw [hj, Matrix.mulVec_zero]
      · have hl := Lpos _ (fun i ↦ hpos 1 i j) (col1 j) hj
        have := fixK _ (cK j (by simpa [J] using hj))
        simp only [c, Matrix.mulVec_smul] at this
        exact smul_right_injective _ (inv_ne_zero hl.ne') this
    exact congrFun (e1.trans e2) i

/-- If both values are nonpositive the group is trivial. -/
theorem embeds_of_nonpos (h : IsTwoValued φ a b) (ha : a ≤ 0) (hb : b ≤ 0) : EmbedsInSym G n := by
  have hneg : ∀ g i j, φ g i j ≤ 0 := fun g i j ↦ by rcases h.val g i j with e | e <;> rw [e] <;> assumption
  have h0 : φ 1 = 0 := by
    ext i j
    refine le_antisymm (hneg 1 i j) ?_
    rw [← h.one_mul' 1, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg_of_nonpos_of_nonpos (hneg 1 i k) (hneg 1 k j)
  have : ∀ g : G, g = 1 := fun g ↦ h.inj (by rw [← h.mul_one' g, h0, Matrix.mul_zero])
  exact ⟨1, fun g k _ ↦ (this g).trans (this k).symm⟩

end TwoValued
