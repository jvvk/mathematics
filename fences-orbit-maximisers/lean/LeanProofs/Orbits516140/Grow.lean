import LeanProofs.Orbits516140.Basic

/-!
# Growing connected posets from trees

The comparability graph of a connected poset `P` has a spanning tree; the order that the tree
generates lies inside `P` and has at least as many linear extensions. From there `P` is reached by
adding one comparable pair at a time, always through partial orders, and the number of linear
extensions never increases. So a family of orders that contains every tree order with `e ≥ t` and
is closed under one-pair extensions with `e ≥ t` contains every connected order with `e ≥ t`
(`Grown.mem`).

Orders on a fixed type are values of `PartialOrder α`; `Q ≤ P` for them means that every relation
of `Q` holds in `P`.
-/

namespace Orbits516140

/-- The comparability graph: distinct comparable elements are adjacent. -/
def compG (α : Type*) [PartialOrder α] : SimpleGraph α where
  Adj a b := a < b ∨ b < a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (lt_irrefl _) (lt_irrefl _)⟩

/-- A poset is connected when its comparability graph is. -/
def Conn (α : Type*) [PartialOrder α] : Prop := (compG α).Connected

section

set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α]

/-- The number of linear extensions of the order `P` on `α`. -/
noncomputable def eo (P : PartialOrder α) : ℕ := Nat.card (@LinExt α _ P)

/-- `P` contains all relations of `Q`. -/
def Sub (Q P : PartialOrder α) : Prop := ∀ a b, Q.le a b → P.le a b

omit [Fintype α] in
theorem Sub.lt {Q P : PartialOrder α} (h : Sub Q P) {a b : α} (hab : Q.lt a b) : P.lt a b := by
  have h1 := (Q.lt_iff_le_not_ge a b).1 hab
  refine (P.lt_iff_le_not_ge a b).2 ⟨h a b h1.1, fun hba => h1.2 ?_⟩
  have : a = b := P.le_antisymm a b (h a b h1.1) hba
  subst this; exact Q.le_refl a

/-- More relations, fewer linear extensions. -/
theorem eo_anti {Q P : PartialOrder α} (h : Sub Q P) : eo P ≤ eo Q := by
  have : Finite (@LinExt α _ Q) := @instFiniteLinExt α _ Q
  refine Nat.card_le_card_of_injective
    (fun σ : @LinExt α _ P => (⟨σ.1, fun a b hab => σ.2 (h.lt hab)⟩ : @LinExt α _ Q)) ?_
  intro σ τ hστ
  exact Subtype.ext (congrArg (fun x : @LinExt α _ Q => x.1) hστ)

/-- `Q'` is `Q` with the single extra relation `x < y`. -/
def AddPair (Q Q' : PartialOrder α) (x y : α) : Prop :=
  ¬ Q.le x y ∧ ∀ a b, Q'.le a b ↔ Q.le a b ∨ (a = x ∧ b = y)

/-- One step of the growth: an order strictly inside `P` can be enlarged by one pair inside `P`. -/
theorem exists_addPair {Q P : PartialOrder α} (h : Sub Q P) (hne : ¬ Sub P Q) :
    ∃ Q' x y, AddPair Q Q' x y ∧ Sub Q' P := by
  classical
  -- `x` is `Q`-minimal among the lower ends of missing pairs, `y` is `Q`-maximal for that `x`
  obtain ⟨x, ⟨y₀, hy₀⟩, hx⟩ : ∃ x, (∃ y, P.le x y ∧ ¬ Q.le x y) ∧
      ∀ z, Q.lt z x → ¬ ∃ y, P.le z y ∧ ¬ Q.le z y := by
    have hwf : WellFounded Q.lt := @Finite.wellFounded_of_trans_of_irrefl α _ Q.lt
      ⟨fun a b c => @lt_trans α Q.toPreorder a b c⟩ ⟨@lt_irrefl α Q.toPreorder⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, P.le a b ∧ ¬ Q.le a b := by
      simpa [Sub] using hne
    obtain ⟨x, hx, hmin⟩ := hwf.has_min {x | ∃ y, P.le x y ∧ ¬ Q.le x y} ⟨a, b, hab⟩
    exact ⟨x, hx, fun z hz hz' => hmin z hz' hz⟩
  obtain ⟨y, ⟨hPy, hQy⟩, hy⟩ : ∃ y, (P.le x y ∧ ¬ Q.le x y) ∧
      ∀ z, Q.lt y z → ¬ (P.le x z ∧ ¬ Q.le x z) := by
    have hwf : WellFounded (fun a b => Q.lt b a) :=
      @Finite.wellFounded_of_trans_of_irrefl α _ (fun a b => Q.lt b a)
        ⟨fun a b c hab hbc => @lt_trans α Q.toPreorder c b a hbc hab⟩
        ⟨@lt_irrefl α Q.toPreorder⟩
    obtain ⟨y, hy, hmax⟩ := hwf.has_min {y | P.le x y ∧ ¬ Q.le x y} ⟨y₀, hy₀⟩
    exact ⟨y, hy, fun z hz hz' => hmax z hz' hz⟩
  have hxy : x ≠ y := by rintro rfl; exact hQy (Q.le_refl x)
  have down : ∀ z, Q.le z x → z ≠ x → Q.le z y := by
    intro z hz hzx
    by_contra hc
    refine hx z ((@lt_iff_le_and_ne α Q z x).2 ⟨hz, hzx⟩) ⟨y, P.le_trans _ _ _ (h _ _ hz) hPy, hc⟩
  have up : ∀ z, Q.le y z → z ≠ y → Q.le x z := by
    intro z hz hzy
    by_contra hc
    exact hy z ((@lt_iff_le_and_ne α Q y z).2 ⟨hz, hzy.symm⟩)
      ⟨P.le_trans _ _ _ hPy (h _ _ hz), hc⟩
  have hyx : ¬ Q.le y x := fun hc => hxy (P.le_antisymm _ _ hPy (h _ _ hc))
  let Q' : PartialOrder α :=
    { le := fun a b => Q.le a b ∨ (a = x ∧ b = y)
      lt := fun a b => (Q.le a b ∨ (a = x ∧ b = y)) ∧ ¬ (Q.le b a ∨ (b = x ∧ a = y))
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun a => Or.inl (Q.le_refl a)
      le_trans := by
        rintro a b c (hab | ⟨rfl, rfl⟩) (hbc | ⟨rfl, rfl⟩)
        · exact Or.inl (Q.le_trans _ _ _ hab hbc)
        · by_cases hax : a = b
          · exact Or.inr ⟨hax, rfl⟩
          · exact Or.inl (down a hab hax)
        · by_cases hcy : c = b
          · exact Or.inr ⟨rfl, hcy⟩
          · exact Or.inl (up c hbc hcy)
        · exact absurd rfl hxy
      le_antisymm := by
        rintro a b (hab | ⟨rfl, rfl⟩) (hba | ⟨hb, ha⟩)
        · exact Q.le_antisymm _ _ hab hba
        · subst hb ha; exact absurd hab hyx
        · exact absurd hba hyx
        · exact absurd hb.symm hxy }
  refine ⟨Q', x, y, ⟨hQy, fun a b => Iff.rfl⟩, ?_⟩
  rintro a b (hab | ⟨rfl, rfl⟩)
  · exact h a b hab
  · exact hPy

/-- `Q` is generated by an orientation of a tree: `T` relates neighbours of a tree on `α`, one
way round on each edge, and `Q` is its reflexive transitive closure. -/
def IsTreeOrder (Q : PartialOrder α) : Prop :=
  ∃ T : α → α → Prop, (SimpleGraph.fromRel T).IsTree ∧ (∀ a b, T a b → ¬ T b a) ∧
    ∀ a b, Q.le a b ↔ Relation.ReflTransGen T a b

/-- A connected order contains a tree order. -/
theorem exists_treeOrder (P : PartialOrder α) (hP : @Conn α P) :
    ∃ Q : PartialOrder α, IsTreeOrder Q ∧ Sub Q P := by
  obtain ⟨G, hG, hT⟩ := SimpleGraph.Connected.exists_isTree_le hP
  let T : α → α → Prop := fun a b => G.Adj a b ∧ P.lt a b
  have hTP : ∀ a b, Relation.ReflTransGen T a b → P.le a b := by
    intro a b h
    induction h with
    | refl => exact P.le_refl a
    | tail _ h ih => exact P.le_trans _ _ _ ih (@le_of_lt α P.toPreorder _ _ h.2)
  let Q : PartialOrder α :=
    { le := Relation.ReflTransGen T
      lt := fun a b => Relation.ReflTransGen T a b ∧ ¬ Relation.ReflTransGen T b a
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun a => Relation.ReflTransGen.refl
      le_trans := fun a b c => Relation.ReflTransGen.trans
      le_antisymm := fun a b h h' => P.le_antisymm _ _ (hTP _ _ h) (hTP _ _ h') }
  refine ⟨Q, ⟨T, ?_, fun a b h h' => @lt_asymm α P.toPreorder _ _ h.2 h'.2, fun a b => Iff.rfl⟩,
    hTP⟩
  have : SimpleGraph.fromRel T = G := by
    ext a b
    simp only [SimpleGraph.fromRel_adj, T]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h.1
      · exact h.1.symm
    · intro h
      exact ⟨h.ne, (hG h).imp (fun h' => ⟨h, h'⟩) (fun h' => ⟨h.symm, h'⟩)⟩
  rw [this]; exact hT

/-- What the enumeration delivers: a family `S` of orders on `α` that contains every tree order
with at least `t` linear extensions and every one-pair extension, with at least `t` linear
extensions, of a member. -/
structure Grown (t : ℕ) (S : Set (PartialOrder α)) : Prop where
  seed : ∀ Q, IsTreeOrder Q → t ≤ eo Q → Q ∈ S
  step : ∀ Q ∈ S, ∀ Q' x y, AddPair Q Q' x y → t ≤ eo Q' → Q' ∈ S

/-- **Growth lemma.** Such a family contains every connected order with `e ≥ t`. -/
theorem Grown.mem {t : ℕ} {S : Set (PartialOrder α)} (hS : Grown t S) (P : PartialOrder α)
    (hP : @Conn α P) (ht : t ≤ eo P) : P ∈ S := by
  classical
  obtain ⟨Q₀, hQ₀, h₀⟩ := exists_treeOrder P hP
  -- induction on the number of missing pairs
  let miss : PartialOrder α → ℕ := fun Q =>
    (Finset.univ.filter fun p : α × α => P.le p.1 p.2 ∧ ¬ Q.le p.1 p.2).card
  have key : ∀ k Q, miss Q = k → Q ∈ S → Sub Q P → P ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro Q hk hQ hQP
      by_cases hPQ : Sub P Q
      · have : Q = P := PartialOrder.ext fun a b => ⟨hQP a b, hPQ a b⟩
        exact this ▸ hQ
      · obtain ⟨Q', x, y, hadd, hQ'P⟩ := exists_addPair hQP hPQ
        have hxy : Q'.le x y := (hadd.2 x y).2 (Or.inr ⟨rfl, rfl⟩)
        refine ih (miss Q') ?_ Q' rfl (hS.step Q hQ Q' x y hadd (ht.trans (eo_anti hQ'P))) hQ'P
        rw [← hk]
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨(x, y), ?_, ?_⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 ((hadd.2 _ _).2 (Or.inl h))⟩
        · simpa using ⟨hQ'P _ _ hxy, hadd.1⟩
        · simp [hxy]
  exact key _ Q₀ rfl (hS.seed Q₀ hQ₀ (ht.trans (eo_anti h₀))) h₀

/-- `f ≤ e`. -/
theorem orbitCount_le_eo (P : PartialOrder α) : @orbitCount α _ P ≤ eo P := by
  let _ := P
  have h : eo P = Nat.card (α ≃o α) * orbitCount α := card_linExt_eq
  rw [h]; exact Nat.le_mul_of_pos_left _ Nat.card_pos

/-- If every grown order has `f < t`, then every connected order has `f < t`. -/
theorem Grown.orbitCount_lt {t : ℕ} {S : Set (PartialOrder α)} (hS : Grown t S)
    (hf : ∀ P ∈ S, @orbitCount α _ P < t) (P : PartialOrder α) (hP : @Conn α P) :
    @orbitCount α _ P < t := by
  by_cases ht : t ≤ eo P
  · exact hf P (hS.mem P hP ht)
  · exact (orbitCount_le_eo P).trans_lt (not_le.1 ht)

end

end Orbits516140
