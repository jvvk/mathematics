import LeanProofs.TwoValued.Arith

/-!
# Coordinates on the column space, low rank, and the cube argument
-/

open Matrix

namespace TwoValued

variable {G : Type*} [Group G] {n : ℕ} {φ : G → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}

/-- `r = rank E` coordinates determine every coordinate on the image of an idempotent `E`. -/
theorem exists_coords (E : Matrix (Fin n) (Fin n) ℝ) {r : ℕ} (hr : E.rank = r) :
    ∃ (s : Fin r → Fin n) (c : Fin n → Fin r → ℝ), ∀ y, E *ᵥ y = y → ∀ i, y i = ∑ k, c i k * y (s k) := by
  classical
  obtain ⟨κ, f, finj, hspan, hli⟩ := exists_linearIndependent' ℝ E.row
  have := Fintype.ofInjective f finj
  have hcard : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_row, hr]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i, ∃ c : Fin r → ℝ, ∑ k, c k • E.row (f (e k)) = E.row i := by
    intro i
    have h1 : E.row i ∈ Submodule.span ℝ (Set.range (E.row ∘ f)) := by
      rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [← e.surjective.range_comp] at h1
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  choose c hc using hmem
  refine ⟨fun k ↦ f (e k), c, fun y hy i ↦ ?_⟩
  have key : ∀ i, y i = E.row i ⬝ᵥ y := fun i ↦ (congrFun hy i).symm
  rw [key i, ← hc i, sum_dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_dotProduct, ← key, smul_eq_mul]

/-- The same with one coordinate functional replaced by the pairing with a nonzero vector `w` of the row space. -/
theorem exists_coords_extra (E : Matrix (Fin n) (Fin n) ℝ) {r : ℕ} (hr : E.rank = r + 1) (w : Fin n → ℝ)
    (hw : w ≠ 0) (hwE : w ∈ Submodule.span ℝ (Set.range E.row)) :
    ∃ (s : Fin r → Fin n) (c0 : Fin n → ℝ) (c : Fin n → Fin r → ℝ),
      ∀ y, E *ᵥ y = y → ∀ i, y i = c0 i * (w ⬝ᵥ y) + ∑ k, c i k * y (s k) := by
  classical
  let v : Option (Fin n) → (Fin n → ℝ) := fun o ↦ o.elim w E.row
  have h0 : LinearIndepOn ℝ v {none} := LinearIndepOn.singleton (v := v) (i := none) hw
  obtain ⟨B, -, hB, hsp, hli⟩ := exists_linearIndepOn_extension h0 (Set.subset_univ _)
  have hnone : none ∈ B := hB rfl
  have hspan : Submodule.span ℝ (v '' B) = Submodule.span ℝ (Set.range E.row) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨o, -, rfl⟩
      rcases o with _ | i
      · exact hwE
      · exact Submodule.subset_span ⟨i, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact hsp ⟨some i, trivial, rfl⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ some i ∈ B
  have hBS : B = ((insert none (S.image some) : Finset (Option (Fin n))) : Set (Option (Fin n))) := by
    ext o; rcases o with _ | i <;> simp [S, hnone]
  have hcard : S.card = r := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (v '' B)) = B.ncard := by
      have h2 := finrank_span_eq_card (R := ℝ) (b := fun x : B ↦ v x) hli
      rw [← Nat.card_eq_fintype_card] at h2
      change _ = Nat.card B
      rw [← h2, Set.image_eq_range]
    rw [hspan, ← Matrix.rank_eq_finrank_span_row, hr, hBS, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective _)] at h1
    omega
  let e := S.equivFinOfCardEq hcard
  have hmem : ∀ i, ∃ (d : ℝ) (c : Fin r → ℝ), E.row i = d • w + ∑ k, c k • E.row (e.symm k) := by
    intro i
    have h1 : E.row i ∈ Submodule.span ℝ (insert w (Set.range fun k ↦ E.row (e.symm k))) := by
      have h2 : E.row i ∈ Submodule.span ℝ (v '' B) := by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨o, ho, rfl⟩
      rcases o with _ | j
      · exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ ⟨e ⟨j, by simpa [S] using ho⟩, ?_⟩
        simp [v]
    obtain ⟨d, z, hz, hd⟩ := Submodule.mem_span_insert.1 h1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
    exact ⟨d, c, by rw [hd, hc]⟩
  choose c0 c hc using hmem
  refine ⟨fun k ↦ e.symm k, c0, c, fun y hy i ↦ ?_⟩
  have key : ∀ i, y i = E.row i ⬝ᵥ y := fun i ↦ (congrFun hy i).symm
  rw [key i, hc i, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_dotProduct, ← key, smul_eq_mul]

namespace IsTwoValued

/-- Two columns agreeing at finitely many coordinates that determine the rest. -/
theorem ncard_cols_le (h : IsTwoValued φ a b) {r : ℕ} (s : Fin r → Fin n)
    (hs : ∀ y ∈ cols φ, ∀ z ∈ cols φ, (∀ k, y (s k) = z (s k)) → y = z) : (cols φ).ncard ≤ 2 ^ r := by
  classical
  let f : (Fin n → ℝ) → (Fin r → Bool) := fun y k ↦ decide (y (s k) = b)
  have hinj : Set.InjOn f (cols φ) := by
    intro y hy z hz e
    refine hs y hy z hz fun k ↦ ?_
    have := congrFun e k
    simp only [f, decide_eq_decide] at this
    rcases h.val_col hy (s k) with e1 | e1 <;> rcases h.val_col hz (s k) with e2 | e2 <;> rw [e1, e2] at this ⊢
    · exact this.2 rfl
    · exact (this.1 rfl).symm
  calc (cols φ).ncard ≤ (Set.univ : Set (Fin r → Bool)).ncard :=
        Set.ncard_le_ncard_of_injOn f (fun _ _ ↦ Set.mem_univ _) hinj Set.finite_univ
    _ = 2 ^ r := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp

/-- A group of rank `r` has at most `2 ^ r` distinct columns. -/
theorem ncard_cols_le_rank (h : IsTwoValued φ a b) : (cols φ).ncard ≤ 2 ^ (φ 1).rank := by
  obtain ⟨s, c, hc⟩ := exists_coords (φ 1) rfl
  refine h.ncard_cols_le s fun y hy z hz e ↦ funext fun i ↦ ?_
  rw [hc y (h.fix_col hy) i, hc z (h.fix_col hz) i]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [e k]

theorem embeds_of_rank (h : IsTwoValued φ a b) (hr : 2 ^ (φ 1).rank ≤ n) : EmbedsInSym G n :=
  h.embeds_of_cols (h.ncard_cols_le_rank.trans hr)

/-! ### The cube -/

/-- If three coordinates determine the columns and there are more than six columns, then all vertices of the
three-cube but at most one occur. -/
theorem exists_vertices (h : IsTwoValued φ a b) (s : Fin 3 → Fin n)
    (hs : ∀ y ∈ cols φ, ∀ z ∈ cols φ, (∀ k, y (s k) = z (s k)) → y = z) (h6 : 6 < (cols φ).ncard) :
    ∃ m : Fin 3 → Bool, ∀ v, v ≠ m → ∃ y ∈ cols φ, ∀ k, y (s k) = if v k then b else a := by
  classical
  let f : (Fin n → ℝ) → (Fin 3 → Bool) := fun y k ↦ decide (y (s k) = b)
  have hinj : Set.InjOn f (cols φ) := by
    intro y hy z hz e
    refine hs y hy z hz fun k ↦ ?_
    have := congrFun e k
    simp only [f, decide_eq_decide] at this
    rcases h.val_col hy (s k) with e1 | e1 <;> rcases h.val_col hz (s k) with e2 | e2 <;> rw [e1, e2] at this ⊢
    · exact this.2 rfl
    · exact (this.1 rfl).symm
  have himg : 6 < (f '' cols φ).ncard := by rwa [hinj.ncard_image]
  have hcompl : (f '' cols φ)ᶜ.ncard ≤ 1 := by
    have := Set.ncard_add_ncard_compl (f '' cols φ)
    rw [Nat.card_eq_fintype_card] at this
    simp at this; omega
  have hv : ∀ v ∈ f '' cols φ, ∃ y ∈ cols φ, ∀ k, y (s k) = if v k then b else a := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, hy, fun k ↦ ?_⟩
    by_cases e : y (s k) = b
    · simp [f, e]
    · simp [f, (h.val_col hy (s k)).resolve_right e]
  by_cases hex : ∃ m, m ∉ f '' cols φ
  · obtain ⟨m, hm⟩ := hex
    refine ⟨m, fun v hvm ↦ hv v ?_⟩
    by_contra hv'
    exact hvm ((Set.ncard_le_one (Set.toFinite _)).1 hcompl v hv' m hm)
  · push Not at hex
    exact ⟨fun _ ↦ true, fun v _ ↦ hv v (hex v)⟩

/-- For two directions of the cube one of the two parallel squares is intact. -/
theorem exists_square {m : Fin 3 → Bool} {Y : Set (Fin n → ℝ)} {s : Fin 3 → Fin n}
    (hm : ∀ v, v ≠ m → ∃ y ∈ Y, ∀ k, y (s k) = if v k then b else a) (k l t : Fin 3) (hkl : k ≠ l)
    (hkt : k ≠ t) (hlt : l ≠ t) :
    ∃ z : ℝ, ∀ p q : Bool, ∃ y ∈ Y, y (s k) = (if p then b else a) ∧ y (s l) = (if q then b else a) ∧
      y (s t) = z := by
  refine ⟨if !(m t) then b else a, fun p q ↦ ?_⟩
  obtain ⟨y, hy, hyv⟩ := hm (fun i ↦ if i = k then p else if i = l then q else !(m t)) (fun e ↦ by
    have := congrFun e t
    simp [hkt.symm, hlt.symm] at this)
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · simpa using hyv k
  · simpa [hkl.symm] using hyv l
  · simpa [hkt.symm, hlt.symm] using hyv t

/-- A two-valued affine function on at least seven vertices of the cube is constant, a coordinate, or a
reflected coordinate. -/
theorem affine_shape (hab : a ≠ b) {m : Fin 3 → Bool} {Y : Set (Fin n → ℝ)} {s : Fin 3 → Fin n}
    (hY : ∀ y ∈ Y, ∀ i, y i = a ∨ y i = b)
    (hm : ∀ v, v ≠ m → ∃ y ∈ Y, ∀ k, y (s k) = if v k then b else a) (c0 : ℝ) (c : Fin 3 → ℝ)
    (hf : ∀ y ∈ Y, c0 + ∑ k, c k * y (s k) = a ∨ c0 + ∑ k, c k * y (s k) = b) :
    (∀ k, c k = 0) ∨ ∃ k, (∀ y ∈ Y, c0 + ∑ k, c k * y (s k) = y (s k)) ∨
      (∀ y ∈ Y, c0 + ∑ k, c k * y (s k) = a + b - y (s k)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hsum : ∀ (k l t : Fin 3), k ≠ l → k ≠ t → l ≠ t → ∀ x : Fin 3 → ℝ, ∑ i, x i = x k + x l + x t := by
    intro k l t h1 h2 h3 x
    fin_cases k <;> fin_cases l <;> fin_cases t <;> simp_all [Fin.sum_univ_three] <;> ring
  have pair : ∀ k l t : Fin 3, k ≠ l → k ≠ t → l ≠ t → c k = 0 ∨ c l = 0 := by
    intro k l t h1 h2 h3
    obtain ⟨z, hz⟩ := exists_square hm k l t h1 h2 h3
    obtain ⟨y00, m00, a00, b00, c00⟩ := hz false false
    obtain ⟨y10, m10, a10, b10, c10⟩ := hz true false
    obtain ⟨y01, m01, a01, b01, c01⟩ := hz false true
    obtain ⟨y11, m11, a11, b11, c11⟩ := hz true true
    have e00 := hf _ m00; have e10 := hf _ m10; have e01 := hf _ m01; have e11 := hf _ m11
    rw [hsum k l t h1 h2 h3] at e00 e10 e01 e11
    simp only [a00, b00, c00, a10, b10, c10, a01, b01, c01, a11, b11, c11, Bool.false_eq_true, ite_true,
      ite_false] at e00 e10 e01 e11
    have hk : c k * (b - a) = 0 ∨ c l * (b - a) = 0 := by
      rcases e00 with e00 | e00 <;> rcases e10 with e10 | e10 <;> rcases e01 with e01 | e01 <;>
        rcases e11 with e11 | e11 <;>
        first
        | (left; linarith)
        | (right; linarith)
    exact hk.imp (fun h ↦ (mul_eq_zero.1 h).resolve_right hba) (fun h ↦ (mul_eq_zero.1 h).resolve_right hba)
  have single : ∀ k l t : Fin 3, k ≠ l → k ≠ t → l ≠ t → c k ≠ 0 →
      ((∀ y ∈ Y, c0 + ∑ k, c k * y (s k) = y (s k)) ∨
      (∀ y ∈ Y, c0 + ∑ k, c k * y (s k) = a + b - y (s k))) := by
    intro k l t h1 h2 h3 hk
    have hl : c l = 0 := (pair k l t h1 h2 h3).resolve_left hk
    have ht : c t = 0 := (pair k t l h2 h1 h3.symm).resolve_left hk
    obtain ⟨z, hz⟩ := exists_square hm k l t h1 h2 h3
    obtain ⟨y0, m0, a0, -, -⟩ := hz false false
    obtain ⟨y1, m1, a1, -, -⟩ := hz true false
    have e0 := hf _ m0; have e1 := hf _ m1
    rw [hsum k l t h1 h2 h3, hl, ht] at e0 e1
    simp only [a0, a1, Bool.false_eq_true, ite_true, ite_false, zero_mul, add_zero] at e0 e1
    have hne : c k * (b - a) ≠ 0 := mul_ne_zero hk hba
    rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1
    · exact absurd (by linarith) hne
    · left; intro y hy
      rw [hsum k l t h1 h2 h3, hl, ht]
      rcases hY y hy (s k) with e | e <;> rw [e] <;> linarith
    · right; intro y hy
      rw [hsum k l t h1 h2 h3, hl, ht]
      rcases hY y hy (s k) with e | e <;> rw [e] <;> linarith
    · exact absurd (by linarith) hne
  by_cases h0 : c 0 = 0
  · by_cases h1 : c 1 = 0
    · by_cases h2 : c 2 = 0
      · left; intro k; fin_cases k <;> assumption
      · exact Or.inr ⟨2, single 2 0 1 (by decide) (by decide) (by decide) h2⟩
    · exact Or.inr ⟨1, single 1 0 2 (by decide) (by decide) (by decide) h1⟩
  · exact Or.inr ⟨0, single 0 1 2 (by decide) (by decide) (by decide) h0⟩

/-- **Cube argument.** If all coordinates are affine in three of them on the columns, no coordinate is constant,
and there are more than six columns, then there are at most six rows. -/
theorem ncard_rows_le_six (h : IsTwoValued φ a b) (hab : a ≠ b) (s : Fin 3 → Fin n) (c0 : Fin n → ℝ)
    (c : Fin n → Fin 3 → ℝ) (hc : ∀ y ∈ cols φ, ∀ i, y i = c0 i + ∑ k, c i k * y (s k))
    (hnc : ∀ i, ∃ y ∈ cols φ, ∃ z ∈ cols φ, y i ≠ z i) (h6 : 6 < (cols φ).ncard) : (rows φ).ncard ≤ 6 := by
  classical
  obtain ⟨m, hm⟩ := h.exists_vertices s (fun y hy z hz e ↦ funext fun i ↦ by
    rw [hc y hy i, hc z hz i]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [e k]) h6
  let R : Fin 3 × Bool → (Fin n → ℝ) := fun p j ↦ if p.2 then φ 1 (s p.1) j else a + b - φ 1 (s p.1) j
  have hsub : rows φ ⊆ Set.range R := by
    rintro _ ⟨g, i, rfl⟩
    -- the `i`-th coordinate after `g` is affine in the three coordinates
    have hexp : ∀ y ∈ cols φ, (φ g *ᵥ y) i
        = (∑ j, φ g i j * c0 j) + ∑ k, (∑ j, φ g i j * c j k) * y (s k) := by
      intro y hy
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ j, φ g i j * y j = ∑ j, (φ g i j * c0 j + ∑ k, φ g i j * c j k * y (s k)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              conv_lhs => rw [hc y hy j]
              rw [mul_add, Finset.mul_sum]; simp [mul_assoc]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]; simp [Finset.sum_mul]
    have hshape := affine_shape hab (fun y hy i ↦ h.val_col hy i) hm _ _ (fun y hy ↦ by
      rw [← hexp y hy]; exact h.val_col (h.act_col g hy) i)
    have hentry : ∀ j, (φ g).row i j = (φ g *ᵥ (φ 1).col j) i := fun j ↦ by
      rw [h.mulVec_col, mul_one]; rfl
    rcases hshape with h0 | ⟨k, h1 | h1⟩
    · exfalso
      obtain ⟨y, hy, z, hz, hyz⟩ := hnc i
      have hb : ∀ y ∈ cols φ, y i = (∑ j, φ g i j * c0 j) := by
        intro y hy
        have := hexp _ (h.act_col g⁻¹ hy)
        rw [Matrix.mulVec_mulVec, ← h.mul, mul_inv_cancel, h.fix_col hy] at this
        rw [this]; simp [h0]
      exact hyz ((hb y hy).trans (hb z hz).symm)
    · refine ⟨(k, true), funext fun j ↦ ?_⟩
      rw [hentry, hexp _ ⟨1, j, rfl⟩, h1 _ ⟨1, j, rfl⟩]; simp [R]
    · refine ⟨(k, false), funext fun j ↦ ?_⟩
      rw [hentry, hexp _ ⟨1, j, rfl⟩, h1 _ ⟨1, j, rfl⟩]; simp [R]
  calc (rows φ).ncard ≤ (Set.range R).ncard := Set.ncard_le_ncard hsub (Set.finite_range R)
    _ ≤ Nat.card (Fin 3 × Bool) := by rw [← Set.image_univ, ← Set.ncard_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = 6 := by rw [Nat.card_eq_fintype_card]; rfl

/-- Rank three: at most six columns or at most six rows, provided neither value is zero. -/
theorem rank_three (h : IsTwoValued φ a b) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) (hr : (φ 1).rank = 3) :
    (cols φ).ncard ≤ 6 ∨ (rows φ).ncard ≤ 6 := by
  by_cases h6 : (cols φ).ncard ≤ 6
  · exact Or.inl h6
  right
  push Not at h6
  obtain ⟨s, c, hc⟩ := exists_coords (φ 1) hr
  have hc' : ∀ y ∈ cols φ, ∀ i, y i = 0 + ∑ k, c i k * y (s k) := fun y hy i ↦ by
    rw [zero_add]; exact hc y (h.fix_col hy) i
  refine h.ncard_rows_le_six hab s (fun _ ↦ 0) c hc' (fun i ↦ ?_) h6
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm⟩ := h.exists_vertices s (fun y hy z hz e ↦ funext fun i ↦ by
    rw [hc' y hy i, hc' z hz i]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [e k]) h6
  have hshape := affine_shape hab (fun y hy i ↦ h.val_col hy i) hm 0 (c i) (fun y hy ↦ by
    rw [← hc' y hy i]; exact h.val_col hy i)
  rcases hshape with h0 | ⟨k, hk⟩
  · obtain ⟨y, hy⟩ : (cols φ).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro e; rw [e] at h6; simp at h6
    have := hc' y hy i
    simp only [h0, zero_mul, Finset.sum_const_zero, add_zero] at this
    rcases h.val_col hy i with e | e <;> rw [e] at this
    · exact ha this
    · exact hb this
  · obtain ⟨l, t, h1, h2, h3⟩ : ∃ l t : Fin 3, k ≠ l ∧ k ≠ t ∧ l ≠ t := by
      clear hk; revert k; decide
    obtain ⟨z, hz⟩ := exists_square hm k l t h1 h2 h3
    obtain ⟨y0, m0, a0, -, -⟩ := hz false false
    obtain ⟨y1, m1, a1, -, -⟩ := hz true false
    have e := hcon y0 m0 y1 m1
    simp only [Bool.false_eq_true, ite_true, ite_false] at a0 a1
    rw [hc' y0 m0 i, hc' y1 m1 i] at e
    rcases hk with hk | hk <;> rw [hk y0 m0, hk y1 m1, a0, a1] at e
    · exact hab e
    · exact hab (by linarith)

end IsTwoValued

end TwoValued
