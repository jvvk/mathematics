import LeanProofs.CubeTiling.Main

/-!
# Counting each shape once (Section 12): classes and automorphisms
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {opp : V → V}

/-- The symmetries of the cube: permutations of the facets that respect opposite facets. -/
def syms (opp : V → V) : Finset (Equiv.Perm V) := univ.filter fun γ => ∀ v, γ (opp v) = opp (γ v)

theorem mem_syms {γ : Equiv.Perm V} : γ ∈ syms opp ↔ ∀ v, γ (opp v) = opp (γ v) := by simp [syms]

theorem syms_mul {γ γ' : Equiv.Perm V} (h : γ ∈ syms opp) (h' : γ' ∈ syms opp) : γ * γ' ∈ syms opp := by
  rw [mem_syms] at *; intro v; rw [Equiv.Perm.mul_apply, h', h]; rfl

theorem syms_inv {γ : Equiv.Perm V} (h : γ ∈ syms opp) : γ⁻¹ ∈ syms opp := by
  rw [mem_syms] at *; intro v
  apply γ.injective
  rw [h]; simp

theorem syms_one : (1 : Equiv.Perm V) ∈ syms opp := by rw [mem_syms]; intro v; rfl

/-- The image of a tree under a permutation of the facets. -/
def act (γ : Equiv.Perm V) (T : SimpleGraph V) : SimpleGraph V := T.comap γ.symm

theorem act_adj {γ : Equiv.Perm V} {T : SimpleGraph V} {u v : V} :
    (act γ T).Adj (γ u) (γ v) ↔ T.Adj u v := by simp [act]

theorem act_one (T : SimpleGraph V) : act 1 T = T := by ext u v; exact Iff.rfl

theorem act_mul (γ γ' : Equiv.Perm V) (T : SimpleGraph V) : act (γ * γ') T = act γ (act γ' T) := by
  ext u v; simp [act, Equiv.Perm.mul_def]

/-- Two trees give the same shape when a symmetry of the cube carries one to the other. -/
def sameShape (opp : V → V) : Setoid (SimpleGraph V) where
  r T T' := ∃ γ ∈ syms opp, act γ T = T'
  iseqv := by
    refine ⟨fun T => ⟨1, syms_one, act_one T⟩, ?_, ?_⟩
    · rintro T T' ⟨γ, h, rfl⟩
      exact ⟨γ⁻¹, syms_inv h, by rw [← act_mul, inv_mul_cancel, act_one]⟩
    · rintro T T' T'' ⟨γ, h, rfl⟩ ⟨γ', h', rfl⟩
      exact ⟨γ' * γ, syms_mul h' h, act_mul _ _ _⟩

/-- The number of shapes given by a set of trees. -/
def numShapes (opp : V → V) (S : Finset (SimpleGraph V)) : ℕ :=
  #(S.image fun T => Quotient.mk (sameShape opp) T)

/-- The automorphisms of a tree. -/
def auts (opp : V → V) (T : SimpleGraph V) : Finset (Equiv.Perm V) := (syms opp).filter fun γ => act γ T = T

def SymInv (opp : V → V) (S : Finset (SimpleGraph V)) : Prop := ∀ T ∈ S, ∀ γ ∈ syms opp, act γ T ∈ S

/-- Every class counts `#syms` pairs of a tree and an automorphism. -/
theorem numShapes_mul {S : Finset (SimpleGraph V)} (hS : SymInv opp S) :
    numShapes opp S * #(syms opp) = ∑ T ∈ S, #(auts opp T) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => Quotient.mk (sameShape opp) T)
    (t := S.image fun T => Quotient.mk (sameShape opp) T) fun T hT => mem_image_of_mem _ hT]
  rw [numShapes, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨T0, h0, rfl⟩ := mem_image.1 hc
  rw [Finset.card_eq_sum_card_fiberwise (f := fun γ => act γ T0)
    (t := S.filter fun T => Quotient.mk (sameShape opp) T = Quotient.mk (sameShape opp) T0)]
  · refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    obtain ⟨γ1, g1, g2⟩ := Quotient.exact h2.symm
    refine Finset.card_bij (fun γ _ => γ * γ1⁻¹) ?_ ?_ ?_
    · intro γ hγ
      obtain ⟨a, b⟩ := mem_filter.1 hγ
      refine mem_filter.2 ⟨syms_mul a (syms_inv g1), ?_⟩
      rw [← g2, ← act_mul, inv_mul_cancel_right, g2]; exact b
    · intro γ _ γ' _ e; exact mul_right_cancel e
    · intro γ hγ
      obtain ⟨a, b⟩ := mem_filter.1 hγ
      refine ⟨γ * γ1, mem_filter.2 ⟨syms_mul a g1, ?_⟩, by simp⟩
      rw [act_mul, g2]; exact b
  · intro γ hγ
    have hγ' := mem_coe.1 hγ
    refine mem_coe.2 (mem_filter.2 ⟨hS _ h0 _ hγ', Quotient.sound ?_⟩)
    exact (sameShape opp).symm ⟨γ, hγ', rfl⟩

theorem sum_auts (S : Finset (SimpleGraph V)) :
    ∑ T ∈ S, #(auts opp T) = ∑ γ ∈ syms opp, #(S.filter fun T => act γ T = T) := by
  simp only [auts, Finset.card_filter]; exact Finset.sum_comm

theorem act_tree {γ : Equiv.Perm V} {T : SimpleGraph V} (h : T.IsTree) : (act γ T).IsTree := by
  have e : T ≃g act γ T := ⟨γ, act_adj⟩
  exact e.isTree_iff.1 h

theorem act_legal {γ : Equiv.Perm V} (hγ : γ ∈ syms opp) {T : SimpleGraph V} (h : Legal opp T) :
    Legal opp (act γ T) := by
  refine ⟨act_tree h.tree, fun v hv => ?_⟩
  obtain ⟨u, rfl⟩ := γ.surjective v
  rw [← mem_syms.1 hγ, act_adj] at hv
  exact h.noOpp u hv

/-- A way to roll along the image of `T` gives a way to roll along `T`. -/
def Rolling.back {ι : Type} [DecidableEq ι] {γ : Equiv.Perm V} (hγ : γ ∈ syms opp) {T : SimpleGraph V}
    (R : Rolling opp (act γ T) ι) : Rolling opp T ι where
  pos v := R.pos (γ v)
  face u v := R.face (γ u) (γ v)
  frame u := by
    have hs := mem_syms.1 hγ
    have h := R.frame (γ u)
    exact ⟨h.self, fun v => by rw [hs]; exact h.neg _, fun v h1 h2 => h.axis _ (fun e => h1 (γ.injective e))
      fun e => h2 (γ.injective (by rw [e, hs])), fun v w h1 h2 e => γ.injective (h.inj _ _
      (fun e => h1 (γ.injective e)) (fun e => h2 (γ.injective (by rw [e, hs]))) e)⟩
  step u v e := R.step _ _ (act_adj.2 e)
  roll u v e := by
    have hs := mem_syms.1 hγ
    funext w
    rw [R.roll _ _ (act_adj.2 e)]
    unfold turn
    simp only [← hs, γ.injective.eq_iff]

theorem act_labelling {ι : Type} [DecidableEq ι] {M : ℕ} {γ : Equiv.Perm V} (hγ : γ ∈ syms opp)
    {T : SimpleGraph V} (h : HasLabelling ι M opp T) : HasLabelling ι M opp (act γ T) := by
  intro R
  obtain ⟨c, φ, h⟩ := h (R.back hγ)
  refine ⟨c, φ, fun z => ?_⟩
  obtain ⟨v, h1, h2⟩ := h z
  refine ⟨γ v, h1, fun w hw => ?_⟩
  obtain ⟨u, rfl⟩ := γ.surjective w
  rw [h2 u hw]

/-- The unfolding along `T` tiles, however the cube is rolled. -/
def TreeTiles (ι : Type) [DecidableEq ι] [Fintype ι] (opp : V → V) (T : SimpleGraph V) : Prop :=
  ∀ R : Rolling opp T ι, Tiles R.pos

theorem act_tiles {ι : Type} [DecidableEq ι] [Fintype ι] {γ : Equiv.Perm V} (hγ : γ ∈ syms opp)
    {T : SimpleGraph V} (h : TreeTiles ι opp T) : TreeTiles ι opp (act γ T) := by
  intro R
  have h1 := h (R.back hγ)
  have h2 : body (R.back hγ).pos = body R.pos := by
    unfold body
    exact γ.surjective.iUnion_comp fun v => unitCube (R.pos v)
  unfold Tiles at h1 ⊢
  rwa [h2] at h1

theorem legal_inv : SymInv opp (legalTrees opp) := fun T hT γ hγ =>
  mem_filter.2 ⟨mem_univ _, act_legal hγ (mem_filter.1 hT).2⟩

/-- The symmetry that permutes the coordinates by `z.2` and flips the signs marked by `z.1`. -/
def sg {d : ℕ} (z : (Fin d → Bool) × Equiv.Perm (Fin d)) : Equiv.Perm (Facet d) where
  toFun v := (z.2 v.1, xor v.2 (z.1 v.1))
  invFun v := (z.2.symm v.1, xor v.2 (z.1 (z.2.symm v.1)))
  left_inv v := Prod.ext (by simp) (by simp)
  right_inv v := Prod.ext (by simp) (by simp)

theorem sg_apply {d : ℕ} (z : (Fin d → Bool) × Equiv.Perm (Fin d)) (v : Facet d) :
    sg z v = (z.2 v.1, xor v.2 (z.1 v.1)) := rfl

theorem sg_mem {d : ℕ} (z : (Fin d → Bool) × Equiv.Perm (Fin d)) : sg z ∈ syms (facetOpp (d := d)) := by
  rw [mem_syms]
  intro v
  rw [sg_apply, sg_apply]
  refine Prod.ext rfl ?_
  show xor (!v.2) (z.1 v.1) = !(xor v.2 (z.1 v.1))
  simp

theorem exists_sg {d : ℕ} {γ : Equiv.Perm (Facet d)} (hγ : γ ∈ syms (facetOpp (d := d))) : ∃ z, sg z = γ := by
  rw [mem_syms] at hγ
  have hpt : ∀ (i : Fin d) (c : Bool), γ (i, c) = ((γ (i, false)).1, xor c (γ (i, false)).2) := by
    intro i c
    cases c with
    | false => exact Prod.ext rfl (Bool.false_xor _).symm
    | true =>
      have h1 : γ (i, true) = facetOpp (γ (i, false)) := hγ (i, false)
      rw [h1]; exact Prod.ext rfl (Bool.true_xor _).symm
  have hinj : Function.Injective fun i : Fin d => (γ (i, false)).1 := by
    intro i j e
    dsimp only at e
    have h1 : γ (i, false) = γ (j, xor (γ (i, false)).2 (γ (j, false)).2) := by
      rw [hpt j]; refine Prod.ext e ?_; simp
    exact congrArg Prod.fst (γ.injective h1)
  refine ⟨(fun i => (γ (i, false)).2, Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)), ?_⟩
  ext v
  obtain ⟨i, c⟩ := v
  exact (hpt i c).symm

theorem sg_inj {d : ℕ} : Function.Injective (sg (d := d)) := by
  intro z z' e
  have h1 : ∀ i, (z.2 i, z.1 i) = (z'.2 i, z'.1 i) := fun i => by
    have := congrArg (fun g : Equiv.Perm (Facet d) => g (i, false)) e
    have e2 : ((z.2 i, xor false (z.1 i)) : Fin d × Bool) = (z'.2 i, xor false (z'.1 i)) := this
    simpa using e2
  exact Prod.ext (funext fun i => congrArg Prod.snd (h1 i)) (Equiv.ext fun i => congrArg Prod.fst (h1 i))

theorem syms_eq (d : ℕ) : syms (facetOpp (d := d)) = univ.image sg := by
  ext γ
  rw [mem_image]
  exact ⟨fun h => by obtain ⟨z, hz⟩ := exists_sg h; exact ⟨z, mem_univ _, hz⟩, fun ⟨z, _, hz⟩ => hz ▸ sg_mem z⟩

/-- The number of symmetries of the `d`-cube. -/
theorem card_syms (d : ℕ) : #(syms (facetOpp (d := d))) = 2 ^ d * d.factorial := by
  rw [syms_eq, Finset.card_image_of_injective _ sg_inj, Finset.card_univ, Fintype.card_prod, Fintype.card_perm]
  simp

/-- The exact number of legal trees. -/
theorem legal_count (hopp : IsPairing opp) (hN : 2 ≤ Fintype.card V) :
    (#(legalTrees opp) : ℝ) * Fintype.card V =
      (Fintype.card V : ℝ) ^ (Fintype.card V - 1) * (1 - 2 / Fintype.card V) ^ (Fintype.card V / 2) := by
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rw [← legal_exact hopp hN]
  have e : legalTrees opp = univ.filter fun T => T.IsTree ∧ Legal opp T := by
    ext T
    simp only [legalTrees, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.tree, h⟩, fun h => h.2⟩
  have e' : (rootedTrees V).filter (NoOpp opp) = (rootedTrees V).filter fun q => Legal opp (gr q) := by
    refine Finset.filter_congr fun q hq => ?_
    obtain ⟨o, H⟩ := mem_rooted.1 hq
    exact ⟨legal_gr H hopp, fun h v hv => h.noOpp v (H.adj.2 (Or.inl hv))⟩
  rw [e, e']
  exact_mod_cast le_antisymm (trees_le_rooted (Legal opp)) (rooted_le_trees (Legal opp))

/-! ### Groups of automorphisms -/

/-- The points moved by a permutation. -/
def moved (γ : Equiv.Perm V) : Finset V := univ.filter fun v => γ v ≠ v

/-- Few automorphisms, or half of them move many points. -/
theorem auts_le (T : SimpleGraph V) (h : ℕ) :
    #(auts opp T) ≤ 2 * #((auts opp T).filter fun γ => h ≤ #(moved γ)) + (4 * h) ^ (4 * h) := by
  set G := auts opp T with hG
  have g1 : ∀ γ ∈ G, ∀ γ' ∈ G, γ * γ' ∈ G := fun γ a γ' b => by
    obtain ⟨a1, a2⟩ := mem_filter.1 a
    obtain ⟨b1, b2⟩ := mem_filter.1 b
    exact mem_filter.2 ⟨syms_mul a1 b1, by rw [act_mul, b2, a2]⟩
  by_cases hbig : ∃ γ0 ∈ G, 2 * h ≤ #(moved γ0)
  · obtain ⟨γ0, h0, h1⟩ := hbig
    have h2 : #(G.filter fun γ => ¬ h ≤ #(moved γ)) ≤ #(G.filter fun γ => h ≤ #(moved γ)) := by
      refine Finset.card_le_card_of_injOn (fun γ => γ0 * γ) ?_ fun a _ b _ e => mul_left_cancel e
      intro γ hγ
      obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hγ)
      refine mem_coe.2 (mem_filter.2 ⟨g1 _ h0 _ a, ?_⟩)
      show h ≤ #(moved (γ0 * γ))
      have : moved γ0 ⊆ moved (γ0 * γ) ∪ moved γ := by
        intro v hv
        by_cases hv' : γ v = v
        · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rw [Equiv.Perm.mul_apply, hv']; exact (mem_filter.1 hv).2
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hv'⟩)
      have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      omega
    have h3 := Finset.card_filter_add_card_filter_not (s := G) (fun γ => h ≤ #(moved γ))
    omega
  · push Not at hbig
    let U : Finset V := G.biUnion moved
    have hhalf : ∀ u ∈ U, #G ≤ 2 * #(G.filter fun γ => γ u ≠ u) := by
      intro u hu
      obtain ⟨γ1, h1, h2⟩ := mem_biUnion.1 hu
      have h2 := (mem_filter.1 h2).2
      have h3 : #(G.filter fun γ => ¬ γ u ≠ u) ≤ #(G.filter fun γ => γ u ≠ u) := by
        refine Finset.card_le_card_of_injOn (fun γ => γ1 * γ) ?_ fun a _ b _ e => mul_left_cancel e
        intro γ hγ
        obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hγ)
        rw [not_not] at b
        refine mem_coe.2 (mem_filter.2 ⟨g1 _ h1 _ a, ?_⟩)
        rw [Equiv.Perm.mul_apply, b]; exact h2
      have h4 := Finset.card_filter_add_card_filter_not (s := G) (fun γ => γ u ≠ u)
      omega
    have hU : #U ≤ 4 * h := by
      have hG0 : 0 < #G := Finset.card_pos.2 ⟨1, mem_filter.2 ⟨syms_one, act_one T⟩⟩
      have h1 : #U * #G ≤ 2 * ∑ γ ∈ G, #(moved γ) := by
        calc #U * #G = ∑ _u ∈ U, #G := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ U, 2 * #(G.filter fun γ => γ u ≠ u) := Finset.sum_le_sum hhalf
          _ = 2 * ∑ γ ∈ G, #(U.filter fun u => γ u ≠ u) := by
              rw [← Finset.mul_sum]; simp only [Finset.card_filter]; rw [Finset.sum_comm]
          _ ≤ _ := by
              gcongr with γ _
              exact fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
      have h2 : ∑ γ ∈ G, #(moved γ) ≤ #G * (2 * h) := by
        refine (Finset.sum_le_card_nsmul _ _ (2 * h) fun γ hγ => (hbig γ hγ).le).trans ?_
        rw [smul_eq_mul]
      refine Nat.le_of_mul_le_mul_right (h1.trans ?_) hG0
      nlinarith
    have hfin : #G ≤ #U ^ #U := by
      have hmap : ∀ γ ∈ G, ∀ u ∈ U, γ u ∈ U := by
        intro γ hγ u hu
        by_cases e : γ u = u
        · rw [e]; exact hu
        · exact mem_biUnion.2 ⟨γ, hγ, mem_filter.2 ⟨mem_univ _, fun e' => e (γ.injective e')⟩⟩
      have : #U ^ #U = #(Fintype.piFinset fun _ : U => U) := by simp [Fintype.card_piFinset]
      rw [this]
      refine Finset.card_le_card_of_injOn (fun γ (u : U) => γ u) ?_ ?_
      · intro γ hγ
        exact mem_coe.2 (Fintype.mem_piFinset.2 fun u => hmap γ (mem_coe.1 hγ) u u.2)
      · intro γ hγ γ' hγ' e
        ext v
        by_cases hv : v ∈ U
        · exact congrFun e ⟨v, hv⟩
        · have h1 : ∀ γ ∈ G, γ v = v := fun γ hγ => by
            by_contra hne
            exact hv (mem_biUnion.2 ⟨γ, hγ, mem_filter.2 ⟨mem_univ _, hne⟩⟩)
          rw [h1 γ (mem_coe.1 hγ), h1 γ' (mem_coe.1 hγ')]
    have h5 : #U ^ #U ≤ (4 * h) ^ (4 * h) := by
      rcases Nat.eq_zero_or_pos h with rfl | hh
      · have : #U = 0 := by omega
        rw [this]
      · exact (Nat.pow_le_pow_left hU _).trans (Nat.pow_le_pow_right (by omega) hU)
    omega

end CubeTiling
