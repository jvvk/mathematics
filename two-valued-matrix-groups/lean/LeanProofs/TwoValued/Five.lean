import LeanProofs.TwoValued.Basic

/-!
# Five directions

If the columns of the group are `± t₀, …, ± t₃, ± w` with `t₀ + t₁ + t₂ + t₃ = 0` as the only relation, then the group
embeds in `S₄ × C₂ × C₂` and hence in `S₈`. The eight objects permuted are the four pairs `{t i, - t i}`, the
two sets `{t₀, …, t₃}` and its negative, and `{w}`, `{-w}`.
-/

open Matrix

namespace TwoValued

open IsTwoValued (cols rows)

variable {G : Type*} [Group G] {n : ℕ} {φ : G → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}

/-- A family of at most `m` sets of vectors permuted faithfully by the group gives an embedding in `S_m`. -/
theorem embeds_of_sets (h : IsTwoValued φ a b) {m : ℕ} (Z : Set (Set (Fin n → ℝ))) (hf : Z.Finite)
    (hc : Z.ncard ≤ m) (hm : ∀ g, ∀ s ∈ Z, (φ g *ᵥ ·) '' s ∈ Z) (h1 : ∀ s ∈ Z, ∀ y ∈ s, φ 1 *ᵥ y = y)
    (hfaith : ∀ g, (∀ s ∈ Z, (φ g *ᵥ ·) '' s = s) → g = 1) : EmbedsInSym G m := by
  let _ : MulAction G Z :=
    { smul := fun g s ↦ ⟨(φ g *ᵥ ·) '' s.1, hm g _ s.2⟩
      one_smul := fun s ↦ Subtype.ext (by
        change (φ 1 *ᵥ ·) '' s.1 = s.1
        rw [Set.image_congr (h1 _ s.2)]; simp)
      mul_smul := fun g k s ↦ Subtype.ext (by
        change (φ (g * k) *ᵥ ·) '' s.1 = (φ g *ᵥ ·) '' ((φ k *ᵥ ·) '' s.1)
        rw [Set.image_image]
        refine Set.image_congr fun y _ ↦ ?_
        rw [h.mul, Matrix.mulVec_mulVec]) }
  have := hf.fintype
  have hcard : Fintype.card Z ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hc
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨(Equiv.Perm.viaEmbeddingHom ι).comp (MulAction.toPermHom G Z), ?_⟩
  refine (Equiv.Perm.viaEmbeddingHom_injective ι).comp ((injective_iff_map_eq_one _).2 fun g hg ↦ ?_)
  refine hfaith g fun s hs ↦ ?_
  exact congrArg (fun p : Equiv.Perm Z ↦ (p ⟨s, hs⟩).1) hg

/-- The columns together with their negatives. -/
def symCols (φ : G → Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) := {y | y ∈ cols φ ∨ -y ∈ cols φ}

omit [Group G] in
theorem neg_mem_symCols {y : Fin n → ℝ} (hy : y ∈ symCols φ) : -y ∈ symCols φ := by
  rcases hy with h | h
  · exact Or.inr (by rwa [neg_neg])
  · exact Or.inl h

theorem act_symCols (h : IsTwoValued φ a b) (g : G) {y : Fin n → ℝ} (hy : y ∈ symCols φ) :
    φ g *ᵥ y ∈ symCols φ := by
  rcases hy with hy | hy
  · exact Or.inl (h.act_col g hy)
  · right; rw [← Matrix.mulVec_neg]; exact h.act_col g hy

theorem fix_symCols (h : IsTwoValued φ a b) {y : Fin n → ℝ} (hy : y ∈ symCols φ) : φ 1 *ᵥ y = y := by
  rcases hy with hy | hy
  · exact h.fix_col hy
  · have := h.fix_col hy
    rwa [Matrix.mulVec_neg, neg_inj] at this

theorem finite_symCols (h : IsTwoValued φ a b) : (symCols φ).Finite := by
  have : symCols φ ⊆ cols φ ∪ Neg.neg '' cols φ := by
    rintro y (hy | hy)
    · exact Or.inl hy
    · exact Or.inr ⟨-y, hy, neg_neg y⟩
  exact (h.finite_cols.union (h.finite_cols.image _)).subset this

/-- Faithful action on the columns and their negatives. -/
theorem embeds_of_symCols (h : IsTwoValued φ a b) (hc : (symCols φ).ncard ≤ n) : EmbedsInSym G n := by
  refine h.embeds_of_set _ (finite_symCols h) hc (fun g y hy ↦ act_symCols h g hy)
    (fun y hy ↦ fix_symCols h hy) fun g hg ↦ ?_
  apply h.inj
  ext i j
  have := congrFun (hg _ (Or.inl ⟨1, j, rfl⟩)) i
  rw [h.mulVec_col, mul_one] at this
  exact this

theorem embeds_of_five (h : IsTwoValued φ a b) (t : Fin 4 → Fin n → ℝ) (w : Fin n → ℝ)
    (ht : ∀ i, t i ∈ symCols φ) (hw : w ∈ symCols φ)
    (hall : ∀ y ∈ symCols φ, (∃ i, y = t i ∨ y = -t i) ∨ y = w ∨ y = -w) (hsum : ∑ i, t i = 0)
    (hLI : ∀ (α : Fin 4 → ℝ) (β : ℝ), ∑ i, α i • t i + β • w = 0 → β = 0 ∧ ∀ i j, α i = α j) :
    EmbedsInSym G 8 := by
  classical
  have back : ∀ g, ∀ y ∈ symCols φ, φ g⁻¹ *ᵥ (φ g *ᵥ y) = y := fun g y hy ↦ by
    rw [Matrix.mulVec_mulVec, ← h.mul, inv_mul_cancel, fix_symCols h hy]
  -- the vectors `t i` are pairwise independent
  have tne : ∀ i j, i ≠ j → ∀ e : ℝ, t i ≠ e • t j := by
    intro i j hij e he
    obtain ⟨-, h2⟩ := hLI (fun x ↦ (if x = i then 1 else 0) - if x = j then e else 0) 0 (by
      simp [sub_smul, Finset.sum_sub_distrib, ite_smul, he])
    obtain ⟨x, hx1, hx2⟩ : ∃ x : Fin 4, x ≠ i ∧ x ≠ j :=
      (by decide : ∀ i j : Fin 4, ∃ x : Fin 4, x ≠ i ∧ x ≠ j) i j
    have := h2 i x
    simp [hij, hx1, hx2] at this
  have une : ∀ g i j, i ≠ j → ∀ e : ℝ, φ g *ᵥ t i ≠ e • (φ g *ᵥ t j) := by
    intro g i j hij e he
    have := congrArg (φ g⁻¹ *ᵥ ·) he
    simp only [Matrix.mulVec_smul, back g _ (ht _)] at this
    exact tne i j hij e this
  -- no `t i` is sent to `± w`
  have claim : ∀ g i, φ g *ᵥ t i ≠ w ∧ φ g *ᵥ t i ≠ -w := by
    intro g i
    have rep : ∀ j, ∃ (α : Fin 4 → ℝ) (β : ℝ), φ g *ᵥ t j = ∑ i, α i • t i + β • w ∧
        ((β = 0 ∧ φ g *ᵥ t j ≠ w ∧ φ g *ᵥ t j ≠ -w) ∨
          (β = 1 ∧ φ g *ᵥ t j = w) ∨ (β = -1 ∧ φ g *ᵥ t j = -w)) := by
      intro j
      by_cases e1 : φ g *ᵥ t j = w
      · exact ⟨0, 1, by simp [e1], Or.inr (Or.inl ⟨rfl, e1⟩)⟩
      by_cases e2 : φ g *ᵥ t j = -w
      · exact ⟨0, -1, by simp [e2], Or.inr (Or.inr ⟨rfl, e2⟩)⟩
      rcases hall _ (act_symCols h g (ht j)) with ⟨i, e | e⟩ | e | e
      · exact ⟨Pi.single i 1, 0, by simp [e, Pi.single_apply, ite_smul], Or.inl ⟨rfl, e1, e2⟩⟩
      · exact ⟨Pi.single i (-1), 0, by simp [e, Pi.single_apply, ite_smul], Or.inl ⟨rfl, e1, e2⟩⟩
      · exact absurd e e1
      · exact absurd e e2
    choose α β hrep hβ using rep
    have hz : ∑ i, (∑ j, α j i) • t i + (∑ j, β j) • w = 0 := by
      have h0 : ∑ j, φ g *ᵥ t j = 0 := by rw [← Matrix.mulVec_sum, hsum, Matrix.mulVec_zero]
      rw [← h0, Finset.sum_congr rfl fun j _ ↦ hrep j, Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_smul]
    have hβ0 := (hLI _ _ hz).1
    by_contra hcon
    have hi : β i ≠ 0 := by
      rcases hβ i with ⟨-, e1, e2⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd ⟨e1, e2⟩ hcon
      · rw [e]; norm_num
      · rw [e]; norm_num
    obtain ⟨j, hj, hjβ⟩ : ∃ j, j ≠ i ∧ β j ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [Finset.sum_eq_single i (fun j _ hj ↦ hno j hj) (by simp)] at hβ0
      exact hi hβ0
    rcases hβ i with ⟨e, -⟩ | ⟨-, e1⟩ | ⟨-, e1⟩
    · exact hi e
    · rcases hβ j with ⟨e, -⟩ | ⟨-, e2⟩ | ⟨-, e2⟩
      · exact hjβ e
      · exact une g j i hj 1 (by rw [e1, e2, one_smul])
      · exact une g j i hj (-1) (by rw [e1, e2, neg_smul, one_smul])
    · rcases hβ j with ⟨e, -⟩ | ⟨-, e2⟩ | ⟨-, e2⟩
      · exact hjβ e
      · exact une g j i hj (-1) (by rw [e1, e2, neg_smul, one_smul, neg_neg])
      · exact une g j i hj 1 (by rw [e1, e2, one_smul])
  have actw : ∀ g, φ g *ᵥ w = w ∨ φ g *ᵥ w = -w := by
    intro g
    rcases hall _ (act_symCols h g hw) with ⟨i, e | e⟩ | e | e
    · exfalso
      have := back g w hw
      rw [e] at this; exact (claim g⁻¹ i).1 this
    · exfalso
      have := back g w hw
      rw [e, Matrix.mulVec_neg] at this
      exact (claim g⁻¹ i).2 (by rw [← this, neg_neg])
    · exact Or.inl e
    · exact Or.inr e
  have actt : ∀ g, ∃ (π : Fin 4 → Fin 4) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ Function.Surjective π ∧
      ∀ i, φ g *ᵥ t i = ε • t (π i) := by
    intro g
    have : ∀ i, ∃ (j : Fin 4) (δ : ℝ), (δ = 1 ∨ δ = -1) ∧ φ g *ᵥ t i = δ • t j := by
      intro i
      rcases hall _ (act_symCols h g (ht i)) with ⟨j, e | e⟩ | e | e
      · exact ⟨j, 1, Or.inl rfl, by rw [e, one_smul]⟩
      · exact ⟨j, -1, Or.inr rfl, by rw [e, neg_smul, one_smul]⟩
      · exact absurd e (claim g i).1
      · exact absurd e (claim g i).2
    choose π δ hδ hπ using this
    have hinj : Function.Injective π := by
      intro i j hij
      by_contra hne
      refine une g i j hne (δ i * δ j) ?_
      rw [hπ i, hπ j, hij, smul_smul]
      rcases hδ i with e | e <;> rcases hδ j with e' | e' <;> rw [e, e'] <;> norm_num
    have hbij := Finite.injective_iff_bijective.1 hinj
    let e := Equiv.ofBijective π hbij
    have hz : ∑ j, δ (e.symm j) • t j + (0 : ℝ) • w = 0 := by
      have h0 : ∑ i, φ g *ᵥ t i = 0 := by rw [← Matrix.mulVec_sum, hsum, Matrix.mulVec_zero]
      rw [zero_smul, add_zero, ← h0, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [e.symm_apply_apply, hπ i]; rfl
    have hconst := (hLI _ _ hz).2
    refine ⟨π, δ 0, hδ 0, hbij.2, fun i ↦ ?_⟩
    have := hconst (e i) (e 0)
    simp only [e.symm_apply_apply] at this
    rw [hπ i, this]
  let Z : Set (Set (Fin n → ℝ)) :=
    Set.range (fun i ↦ ({t i, -t i} : Set (Fin n → ℝ))) ∪
      ({Set.range t, Set.range fun i ↦ -t i} ∪ {{w}, {-w}})
  have hZf : Z.Finite := (Set.finite_range _).union ((Set.toFinite _).union (Set.toFinite _))
  refine embeds_of_sets h Z hZf ?_ ?_ ?_ ?_
  · refine (Set.ncard_union_le _ _).trans ?_
    have e1 : (Set.range fun i ↦ ({t i, -t i} : Set (Fin n → ℝ))).ncard ≤ 4 := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
    have e2 := Set.ncard_union_le ({Set.range t, Set.range fun i ↦ -t i} : Set (Set (Fin n → ℝ))) {{w}, {-w}}
    have e3 := Set.ncard_insert_le (Set.range t) ({Set.range fun i ↦ -t i} : Set (Set (Fin n → ℝ)))
    have e4 := Set.ncard_insert_le ({w} : Set (Fin n → ℝ)) ({{-w}} : Set (Set (Fin n → ℝ)))
    rw [Set.ncard_singleton] at e3 e4
    omega
  · intro g s hs
    obtain ⟨π, ε, hε, hsurj, hact⟩ := actt g
    rcases hs with ⟨i, rfl⟩ | (rfl | rfl) | (rfl | rfl)
    · left
      refine ⟨π i, ?_⟩
      simp only [Set.image_pair, Matrix.mulVec_neg, hact]
      rcases hε with rfl | rfl
      · simp
      · simp [Set.pair_comm]
    · right; left
      rw [← Set.range_comp]
      have : (fun y ↦ φ g *ᵥ y) ∘ t = fun i ↦ ε • t (π i) := funext hact
      rw [this]
      rcases hε with rfl | rfl
      · left; simp only [one_smul]; exact hsurj.range_comp t
      · right; simp only [neg_smul, one_smul]; exact hsurj.range_comp fun i ↦ -t i
    · right; left
      rw [← Set.range_comp]
      have : ((fun y ↦ φ g *ᵥ y) ∘ fun i ↦ -t i) = fun i ↦ -(ε • t (π i)) := by
        funext i; simp only [Function.comp, Matrix.mulVec_neg, hact]
      rw [this]
      rcases hε with rfl | rfl
      · right; simp only [one_smul]; exact hsurj.range_comp fun i ↦ -t i
      · left; simp only [neg_smul, one_smul, neg_neg]; exact hsurj.range_comp t
    · right; right
      rw [Set.image_singleton]
      rcases actw g with e | e <;> rw [e]
      · exact Or.inl rfl
      · exact Or.inr rfl
    · right; right
      rw [Set.image_singleton, Matrix.mulVec_neg]
      rcases actw g with e | e <;> rw [e]
      · exact Or.inr rfl
      · left; rw [neg_neg]
  · intro s hs y hy
    refine fix_symCols h ?_
    rcases hs with ⟨i, rfl⟩ | (rfl | rfl) | (rfl | rfl)
    · rcases hy with rfl | rfl
      · exact ht i
      · exact neg_mem_symCols (ht i)
    · obtain ⟨i, rfl⟩ := hy; exact ht i
    · obtain ⟨i, rfl⟩ := hy; exact neg_mem_symCols (ht i)
    · rw [Set.mem_singleton_iff.1 hy]; exact hw
    · rw [Set.mem_singleton_iff.1 hy]; exact neg_mem_symCols hw
  · intro g hg
    have fw : φ g *ᵥ w = w := by
      have := hg {w} (Or.inr (Or.inr (Or.inl rfl)))
      rwa [Set.image_singleton, Set.singleton_eq_singleton_iff] at this
    have ft : ∀ i, φ g *ᵥ t i = t i := by
      intro i
      have e1 : (φ g *ᵥ ·) '' ({t i, -t i} : Set (Fin n → ℝ)) = {t i, -t i} := hg _ (Or.inl ⟨i, rfl⟩)
      have e2 := hg (Set.range t) (Or.inr (Or.inl (Or.inl rfl)))
      have m1 : φ g *ᵥ t i ∈ ({t i, -t i} : Set (Fin n → ℝ)) := by rw [← e1]; exact ⟨t i, Or.inl rfl, rfl⟩
      have m2 : φ g *ᵥ t i ∈ Set.range t := by rw [← e2]; exact ⟨t i, ⟨i, rfl⟩, rfl⟩
      rcases m1 with e | e
      · exact e
      · exfalso
        obtain ⟨j, hj⟩ := m2
        rw [Set.mem_singleton_iff.1 e] at hj
        by_cases hij : j = i
        · subst hij
          obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ≠ j :=
            (by decide : ∀ j : Fin 4, ∃ k : Fin 4, k ≠ j) j
          have hz : t j = 0 := by
            funext x; have := congrFun hj x; simp only [Pi.neg_apply] at this; simp; linarith
          exact tne j k hk.symm 0 (by rw [hz, zero_smul])
        · exact tne j i hij (-1) (by rw [hj, neg_smul, one_smul])
    apply h.inj
    ext i j
    have e1 : (φ g).col j = φ g *ᵥ (φ 1).col j := by rw [h.mulVec_col, mul_one]
    have e2 : φ g *ᵥ (φ 1).col j = (φ 1).col j := by
      rcases hall _ (Or.inl ⟨1, j, rfl⟩) with ⟨i, e | e⟩ | e | e <;> rw [e]
      · exact ft i
      · rw [Matrix.mulVec_neg, ft]
      · exact fw
      · rw [Matrix.mulVec_neg, fw]
    exact congrFun (e1.trans e2) i

end TwoValued
