import LeanProofs.Orbits516140.Grow

/-!
# Disjoint sums

* `card_linExt_sigma`: `e(∑ Pᵢ) · ∏ kᵢ! = (∑ kᵢ)! · ∏ e(Pᵢ)`.
* `card_aut_sigma_le`: symmetries of the parts and permutations of isomorphic parts give
  `∏ #Aut(Pᵢ) · ∏ (multiplicity)! ≤ #Aut(∑ Pᵢ)`.
* `orbitCount_sigma_le`: the two together, `f(∑ Pᵢ) · ∏ kᵢ! · ∏ (mult)! ≤ (∑ kᵢ)! · ∏ f(Pᵢ)`.
* `isoSigma`: every finite poset is the disjoint sum of its connected components.
-/

namespace Orbits516140

open Finset

set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! ## Ranking -/

section Rank

variable {γ : Type*} [Fintype γ] {N : ℕ}

theorem exists_rank (g : γ → Fin N) (hg : Function.Injective g) :
    ∃ r : γ ≃ Fin (Fintype.card γ), ∀ x y, r x < r y ↔ g x < g y := by
  let _ : LinearOrder γ := LinearOrder.lift' g hg
  let e := (Fintype.orderIsoFinOfCardEq γ rfl).symm
  exact ⟨e.toEquiv, fun x y => e.lt_iff_lt⟩

/-- The bijection onto `Fin (card γ)` that orders `γ` as `g` does. -/
noncomputable def rank (g : γ → Fin N) (hg : Function.Injective g) : γ ≃ Fin (Fintype.card γ) :=
  (exists_rank g hg).choose

theorem rank_lt (g : γ → Fin N) (hg : Function.Injective g) (x y : γ) :
    rank g hg x < rank g hg y ↔ g x < g y := (exists_rank g hg).choose_spec x y

theorem equiv_eq_of_lt {n : ℕ} (r s : γ ≃ Fin n) (h : ∀ x y, r x < r y ↔ s x < s y) : r = s := by
  let φ : Fin n ≃o Fin n := StrictMono.orderIsoOfSurjective (fun i => s (r.symm i))
    (fun i j hij => (h _ _).1 (by simpa using hij)) (r.symm.trans s).surjective
  have : φ = OrderIso.refl _ := Subsingleton.elim _ _
  ext x
  have h2 := congrArg (fun ψ : Fin n ≃o Fin n => ψ (r x)) this
  have h3 : s (r.symm (r x)) = r x := h2
  rw [Equiv.symm_apply_apply] at h3
  rw [h3]

end Rank

section Sigma

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, PartialOrder (β i)]

theorem sigma_lt_iff {i : ι} {x y : β i} :
    (⟨i, x⟩ : Σ i, β i) < ⟨i, y⟩ ↔ x < y := Sigma.mk_lt_mk_iff

/-- The order that a listing of the sum induces on the part `i`. -/
noncomputable def part {N : ℕ} (σ : (Σ i, β i) ≃ Fin N) (i : ι) : β i ≃ Fin (Fintype.card (β i)) :=
  rank (fun x => σ ⟨i, x⟩) fun _ _ h => sigma_mk_injective (σ.injective h)

omit [Fintype ι] [∀ i, PartialOrder (β i)] in
theorem part_lt {N : ℕ} (σ : (Σ i, β i) ≃ Fin N) (i : ι) (x y : β i) :
    part σ i x < part σ i y ↔ σ ⟨i, x⟩ < σ ⟨i, y⟩ := rank_lt _ _ _ _

/-- Keep the places of each part and list the part there in the order `τ i`. -/
noncomputable def relist {N : ℕ} (σ : (Σ i, β i) ≃ Fin N)
    (τ : ∀ i, β i ≃ Fin (Fintype.card (β i))) : (Σ i, β i) ≃ Fin N :=
  (Equiv.sigmaCongrRight fun i => (τ i).trans (part σ i).symm).trans σ

omit [Fintype ι] [∀ i, PartialOrder (β i)] in
theorem relist_apply {N : ℕ} (σ : (Σ i, β i) ≃ Fin N) (τ) (i : ι) (x : β i) :
    relist σ τ ⟨i, x⟩ = σ ⟨i, (part σ i).symm (τ i x)⟩ := rfl

omit [Fintype ι] [∀ i, PartialOrder (β i)] in
theorem part_relist {N : ℕ} (σ : (Σ i, β i) ≃ Fin N) (τ) (i : ι) :
    part (relist σ τ) i = τ i := by
  apply equiv_eq_of_lt
  intro x y
  rw [part_lt, relist_apply, relist_apply, ← part_lt]
  simp

omit [Fintype ι] [∀ i, PartialOrder (β i)] in
theorem relist_relist {N : ℕ} (σ : (Σ i, β i) ≃ Fin N) (τ) :
    relist (relist σ τ) (part σ) = σ := by
  ext ⟨i, x⟩
  rw [relist_apply, part_relist, relist_apply]
  simp

theorem strictMono_iff {N : ℕ} (σ : (Σ i, β i) ≃ Fin N) :
    StrictMono σ ↔ ∀ i, StrictMono (part σ i) := by
  constructor
  · intro h i x y hxy
    exact (part_lt σ i x y).2 (h (sigma_lt_iff.2 hxy))
  · rintro h ⟨i, x⟩ ⟨j, y⟩ hxy
    cases hxy with
    | fiber _ _ _ h' => exact (part_lt σ i _ _).1 (h i h')

/-- Trading listings: a linear extension of the sum with arbitrary listings of the parts, against
an arbitrary listing of the sum with linear extensions of the parts. -/
noncomputable def trade :
    LinExt (Σ i, β i) × (∀ i, β i ≃ Fin (Fintype.card (β i))) ≃
      ((Σ i, β i) ≃ Fin (Fintype.card (Σ i, β i))) × (∀ i, LinExt (β i)) where
  toFun p := (relist p.1.1 p.2, fun i => ⟨part p.1.1 i, (strictMono_iff _).1 p.1.2 i⟩)
  invFun q := (⟨relist q.1 fun i => (q.2 i).1, (strictMono_iff _).2 fun i => by
    rw [part_relist]; exact (q.2 i).2⟩, part q.1)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact relist_relist _ _
    · funext i; exact part_relist _ _ i
  right_inv q := by
    refine Prod.ext ?_ ?_
    · exact relist_relist _ _
    · funext i; exact Subtype.ext (part_relist _ _ i)

/-- `e(∑ Pᵢ) · ∏ kᵢ! = (∑ kᵢ)! · ∏ e(Pᵢ)`. -/
theorem card_linExt_sigma :
    Nat.card (LinExt (Σ i, β i)) * ∏ i, (Fintype.card (β i)).factorial =
      (Fintype.card (Σ i, β i)).factorial * ∏ i, Nat.card (LinExt (β i)) := by
  classical
  have h := Nat.card_congr (trade (β := β))
  rw [Nat.card_prod, Nat.card_prod, Nat.card_pi, Nat.card_pi] at h
  have h2 : ∀ i, Nat.card (β i ≃ Fin (Fintype.card (β i))) = (Fintype.card (β i)).factorial := by
    intro i
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFin (β i))]
  have h3 : Nat.card ((Σ i, β i) ≃ Fin (Fintype.card (Σ i, β i))) =
      (Fintype.card (Σ i, β i)).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFin _)]
  simpa only [h2, h3] using h

/-! ## Symmetries of a sum -/

/-- An order isomorphism of sums from one of the index sets and of the parts. -/
def sigmaIso {κ : Type*} {δ : κ → Type*} [∀ k, PartialOrder (δ k)] (π : ι ≃ κ)
    (g : ∀ i, β i ≃o δ (π i)) : (Σ i, β i) ≃o Σ k, δ k where
  toEquiv := Equiv.sigmaCongr π fun i => (g i).toEquiv
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Sigma.le_def.1 h
      have hij : i = j := π.injective h1
      subst hij
      exact Sigma.mk_le_mk_iff.2 ((g i).le_iff_le.1 h2)
    · intro h
      obtain ⟨h1, h2⟩ := Sigma.le_def.1 h
      dsimp only at h1
      subst h1
      exact Sigma.mk_le_mk_iff.2 ((g i).le_iff_le.2 h2)

omit [Fintype ι] [∀ i, Fintype (β i)] in
theorem sigmaIso_apply {κ : Type*} {δ : κ → Type*} [∀ k, PartialOrder (δ k)] (π : ι ≃ κ)
    (g : ∀ i, β i ≃o δ (π i)) (i : ι) (x : β i) : sigmaIso π g ⟨i, x⟩ = ⟨π i, g i x⟩ := rfl

/-- If parts of equal colour are isomorphic, then
`∏ #Aut(Pᵢ) · ∏ (size of the colour class)! ≤ #Aut(∑ Pᵢ)`. -/
theorem card_aut_sigma_le [∀ i, Nonempty (β i)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : ι → κ) (hc : ∀ i j, c i = c j → Nonempty (β i ≃o β j)) :
    (∏ i, Nat.card (β i ≃o β i)) * ∏ k, (Fintype.card {i // c i = k}).factorial ≤
      Nat.card ((Σ i, β i) ≃o Σ i, β i) := by
  classical
  have hP : Nat.card {π : Equiv.Perm ι // c ∘ π = c} =
      ∏ k, (Fintype.card {i // c i = k}).factorial := by
    rw [Nat.card_eq_fintype_card, DomMulAct.stabilizer_card]
  have hiso : ∀ (π : {π : Equiv.Perm ι // c ∘ π = c}) (i : ι), Nonempty (β i ≃o β (π.1 i)) :=
    fun π i => hc _ _ (congrFun π.2 i).symm
  let F : (∀ i, β i ≃o β i) × {π : Equiv.Perm ι // c ∘ π = c} → ((Σ i, β i) ≃o Σ i, β i) :=
    fun p => sigmaIso p.2.1 fun i => (p.1 i).trans (hiso p.2 i).some
  have hF : ∀ p i x, F p ⟨i, x⟩ = ⟨p.2.1 i, (hiso p.2 i).some (p.1 i x)⟩ := fun _ _ _ => rfl
  have hinj : Function.Injective F := by
    rintro ⟨a, π⟩ ⟨b, ρ⟩ h
    have hπ : π = ρ := by
      apply Subtype.ext; apply Equiv.ext; intro i
      obtain ⟨x⟩ := (inferInstance : Nonempty (β i))
      have h1 := congrArg (fun φ : (Σ i, β i) ≃o Σ i, β i => (φ ⟨i, x⟩).1) h
      exact h1
    subst hπ
    refine Prod.ext (funext fun i => OrderIso.ext (funext fun x => ?_)) rfl
    have h1 := congrArg (fun φ : (Σ i, β i) ≃o Σ i, β i => φ ⟨i, x⟩) h
    simp only [hF] at h1
    exact (hiso π i).some.injective (sigma_mk_injective h1)
  rw [← hP, ← Nat.card_pi, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective F hinj

/-- `f(∑ Pᵢ) · (∏ kᵢ! · ∏ (class size)!) ≤ (∑ kᵢ)! · ∏ f(Pᵢ)`. -/
theorem orbitCount_sigma_le [∀ i, Nonempty (β i)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : ι → κ) (hc : ∀ i j, c i = c j → Nonempty (β i ≃o β j)) :
    orbitCount (Σ i, β i) *
        ((∏ i, (Fintype.card (β i)).factorial) * ∏ k, (Fintype.card {i // c i = k}).factorial) ≤
      (Fintype.card (Σ i, β i)).factorial * ∏ i, orbitCount (β i) := by
  have hA : 0 < ∏ i, Nat.card (β i ≃o β i) := prod_pos fun i _ => Nat.card_pos
  have h := card_linExt_sigma (β := β)
  rw [card_linExt_eq, prod_congr rfl fun i _ => card_linExt_eq (α := β i), prod_mul_distrib] at h
  refine Nat.le_of_mul_le_mul_left ?_ hA
  calc _ = ((∏ i, Nat.card (β i ≃o β i)) * ∏ k, (Fintype.card {i // c i = k}).factorial) *
        (orbitCount (Σ i, β i) * ∏ i, (Fintype.card (β i)).factorial) := by ring
    _ ≤ Nat.card ((Σ i, β i) ≃o Σ i, β i) *
        (orbitCount (Σ i, β i) * ∏ i, (Fintype.card (β i)).factorial) :=
        Nat.mul_le_mul_right _ (card_aut_sigma_le c hc)
    _ = _ := by rw [← mul_assoc, h]; ring

end Sigma

/-! ## Isomorphic posets, and components -/

section Iso

variable {α β : Type*} [Fintype α] [PartialOrder α] [Fintype β] [PartialOrder β]

theorem card_linExt_congr (φ : α ≃o β) : Nat.card (LinExt α) = Nat.card (LinExt β) := by
  have hc : Fintype.card α = Fintype.card β := Fintype.card_congr φ.toEquiv
  refine Nat.card_congr
    { toFun := fun σ => ⟨φ.symm.toEquiv.trans (σ.1.trans (finCongr hc)), fun a b h =>
        σ.2 (φ.symm.lt_iff_lt.2 h)⟩
      invFun := fun σ => ⟨φ.toEquiv.trans (σ.1.trans (finCongr hc.symm)), fun a b h =>
        σ.2 (φ.lt_iff_lt.2 h)⟩
      left_inv := fun σ => Subtype.ext (by ext x; simp)
      right_inv := fun σ => Subtype.ext (by ext x; simp) }

theorem card_aut_congr (φ : α ≃o β) : Nat.card (α ≃o α) = Nat.card (β ≃o β) :=
  Nat.card_congr
    { toFun := fun a => φ.symm.trans (a.trans φ)
      invFun := fun b => φ.trans (b.trans φ.symm)
      left_inv := fun a => by ext x; simp
      right_inv := fun b => by ext x; simp }

theorem orbitCount_congr (φ : α ≃o β) : orbitCount α = orbitCount β := by
  rw [orbitCount_eq_div, orbitCount_eq_div, card_linExt_congr φ, card_aut_congr φ]

omit [Fintype α] [Fintype β] in
theorem Conn.congr (φ : α ≃o β) (h : Conn α) : Conn β := by
  let ψ : compG α ≃g compG β :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {a b} => or_congr φ.lt_iff_lt φ.lt_iff_lt }
  exact ψ.connected_iff.1 h

end Iso

section Components

variable (α : Type*) [PartialOrder α]

/-- The connected component `c`, with the order of `α`. -/
abbrev Part (c : (compG α).ConnectedComponent) : Type _ := {x : α // x ∈ c.supp}

theorem conn_part (c : (compG α).ConnectedComponent) : Conn (Part α c) :=
  c.connected_toSimpleGraph

/-- A poset is the disjoint sum of its connected components. -/
def isoSigma : α ≃o Σ c : (compG α).ConnectedComponent, Part α c where
  toFun x := ⟨(compG α).connectedComponentMk x, x, rfl⟩
  invFun y := y.2.1
  left_inv x := rfl
  right_inv := by rintro ⟨c, x, rfl⟩; rfl
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Sigma.le_def.1 h
      have : ∀ {c d : (compG α).ConnectedComponent} (h : c = d) (x : Part α c),
          (h ▸ x : Part α d).1 = x.1 := by rintro c _ rfl x; rfl
      have h3 := (Subtype.coe_le_coe.2 h2)
      rwa [this] at h3
    · intro h
      have hc : (compG α).connectedComponentMk a = (compG α).connectedComponentMk b := by
        rcases eq_or_lt_of_le h with rfl | h'
        · rfl
        · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (Or.inl h'))
      refine Sigma.le_def.2 ⟨hc, ?_⟩
      have : ∀ {c d : (compG α).ConnectedComponent} (h : c = d) (x : Part α c),
          (h ▸ x : Part α d).1 = x.1 := by rintro c _ rfl x; rfl
      apply Subtype.coe_le_coe.1
      rw [this]; exact h

end Components

end Orbits516140
