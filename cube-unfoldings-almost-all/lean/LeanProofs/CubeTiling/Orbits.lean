import LeanProofs.CubeTiling.Shapes

/-!
# Trees preserved by a permutation of the facets (Section 12)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {opp : V → V} {γ : Equiv.Perm V}

/-! ### Representatives of the cycles -/

/-- The chosen point of the cycle of `v`. -/
def crep (γ : Equiv.Perm V) (v : V) : V := (Quotient.mk (Equiv.Perm.SameCycle.setoid γ) v).out

theorem crep_same (v : V) : γ.SameCycle (crep γ v) v := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid γ) v

theorem crep_eq {u v : V} (h : γ.SameCycle u v) : crep γ u = crep γ v :=
  congrArg Quotient.out (Quotient.sound (s := Equiv.Perm.SameCycle.setoid γ) h)

theorem crep_crep (v : V) : crep γ (crep γ v) = crep γ v := crep_eq (crep_same v)

theorem crep_map (v : V) : crep γ (γ v) = crep γ v :=
  crep_eq (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

theorem same_fix {u v : V} (h : γ.SameCycle u v) : γ u = u ↔ γ v = v := h.apply_eq_self_iff

/-- One point from each cycle of length at least two. -/
def reps (γ : Equiv.Perm V) : Finset V := univ.filter fun v => γ v ≠ v ∧ crep γ v = v

/-- The points on cycles of length two. -/
def mv2 (γ : Equiv.Perm V) : Finset V := univ.filter fun v => γ v ≠ v ∧ γ (γ v) = v

/-- The points on cycles of length at least three. -/
def mv3 (γ : Equiv.Perm V) : Finset V := univ.filter fun v => γ (γ v) ≠ v

theorem crep_mem {v : V} (h : γ v ≠ v) : crep γ v ∈ reps γ :=
  mem_filter.2 ⟨mem_univ _, fun e => h ((same_fix (crep_same v)).1 e), crep_crep v⟩

theorem reps_card : 6 * #(reps γ) ≤ 3 * #(mv2 γ) + 2 * #(mv3 γ) := by
  have key : ∀ u ∈ reps γ, ∀ v ∈ reps γ, γ.SameCycle u v → u = v := fun u hu v hv h => by
    rw [← (mem_filter.1 hu).2.2, ← (mem_filter.1 hv).2.2]; exact crep_eq h
  have s1 : ∀ v, γ.SameCycle v (γ v) := fun v => Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have s2 : ∀ v, γ.SameCycle v (γ (γ v)) := fun v => (s1 v).trans (s1 _)
  let A := (reps γ).filter fun v => γ (γ v) = v
  let B := (reps γ).filter fun v => ¬ γ (γ v) = v
  have hAB : #A + #B = #(reps γ) := Finset.card_filter_add_card_filter_not _
  have hA : 2 * #A ≤ #(mv2 γ) := by
    have hd : Disjoint A (A.image γ) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨u, hu, e⟩ := mem_image.1 hv'
      have := key u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 (e ▸ s1 u)
      subst this
      exact (mem_filter.1 (mem_filter.1 hu).1).2.1 e
    have : #(A ∪ A.image γ) = 2 * #A := by
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ γ.injective]; ring
    rw [← this]
    refine Finset.card_le_card (Finset.union_subset (fun v hv => ?_) fun v hv => ?_)
    · obtain ⟨a, b⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2.1, b⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      obtain ⟨a, b⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨mem_univ _, fun e => (mem_filter.1 a).2.1 (γ.injective e), by rw [b]⟩
  have hB : 3 * #B ≤ #(mv3 γ) := by
    have hd1 : Disjoint B (B.image γ) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨u, hu, e⟩ := mem_image.1 hv'
      have := key u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 (e ▸ s1 u)
      subst this
      exact (mem_filter.1 (mem_filter.1 hu).1).2.1 e
    have hd2 : Disjoint (B ∪ B.image γ) (B.image fun v => γ (γ v)) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨u, hu, e⟩ := mem_image.1 hv'
      rcases mem_union.1 hv with hv | hv
      · have := key u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 (e ▸ s2 u)
        subst this
        exact (mem_filter.1 hu).2 e
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
        have e' : γ u = w := γ.injective e
        have := key u (mem_filter.1 hu).1 w (mem_filter.1 hw).1 (e' ▸ s1 u)
        subst this
        exact (mem_filter.1 (mem_filter.1 hu).1).2.1 e'
    have : #((B ∪ B.image γ) ∪ B.image fun v => γ (γ v)) = 3 * #B := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_image_of_injective _ γ.injective,
        Finset.card_image_of_injective B (f := fun v => γ (γ v)) fun a b e => γ.injective (γ.injective e)]; ring
    rw [← this]
    refine Finset.card_le_card (Finset.union_subset (Finset.union_subset (fun v hv => ?_) fun v hv => ?_) fun v hv => ?_)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      exact mem_filter.2 ⟨mem_univ _, fun e => (mem_filter.1 hu).2 (γ.injective e)⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      exact mem_filter.2 ⟨mem_univ _, fun e => (mem_filter.1 hu).2 (γ.injective (γ.injective e))⟩
  omega

/-- A map that commutes with `γ` is determined on the moved points by the representatives. -/
theorem eqv_ext {X : Type} {δ : X → X} {g g' : V → X} (hg : ∀ v, g (γ v) = δ (g v))
    (hg' : ∀ v, g' (γ v) = δ (g' v)) (h : ∀ r ∈ reps γ, g r = g' r) {v : V} (hv : γ v ≠ v) : g v = g' v := by
  obtain ⟨i, hi⟩ := (crep_same (γ := γ) v).exists_nat_pow_eq
  rw [← hi]
  generalize hr : crep γ v = r at *
  have h0 := h r (hr ▸ crep_mem hv)
  clear hi
  induction i with
  | zero => simpa using h0
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hg, hg', ih]

/-! ### An edge that is flipped -/

theorem act_iff {T : SimpleGraph V} (h : act γ T = T) (u v : V) : T.Adj (γ u) (γ v) ↔ T.Adj u v := by
  conv_lhs => rw [← h]
  exact act_adj

theorem flipped {T : SimpleGraph V} (hT : T.IsTree) (h : act γ T = T) (hf : ∀ v, γ v ≠ v) :
    ∃ x, T.Adj x (γ x) ∧ γ (γ x) = x := by
  haveI : Nonempty V := hT.connected.nonempty
  obtain ⟨o⟩ := ‹Nonempty V›
  obtain ⟨q, H, rfl⟩ := exists_root hT o
  have hex : ∀ v, ∃ c, c ≠ o ∧ ((Le q v (γ v) ∧ q c = some v ∧ Le q c (γ v)) ∨ (¬ Le q v (γ v) ∧ c = v)) := by
    intro v
    by_cases hv : Le q v (γ v)
    · obtain ⟨c, h1, h2⟩ := hv.child (hf v).symm
      exact ⟨c, fun e => (by rw [e, H.root] at h1; cases h1), Or.inl ⟨hv, h1, h2⟩⟩
    · exact ⟨v, fun e => hv (e ▸ H.root_le _), Or.inr ⟨hv, rfl⟩⟩
  choose e he0 he using hex
  have hlt : #((univ : Finset V).erase o) < #(univ : Finset V) := Finset.card_erase_lt_of_mem (mem_univ _)
  obtain ⟨u, -, v, -, hne, huv⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := e)
    fun v _ => mem_coe.2 (mem_erase.2 ⟨he0 v, mem_univ _⟩)
  have main : ∀ u v, ¬ Le q u (γ u) → q u = some v → Le q u (γ v) → ∃ x, (gr q).Adj x (γ x) ∧ γ (γ x) = x := by
    intro u v h1 h2 h3
    have hadj : (gr q).Adj (γ u) (γ v) := (act_iff h u v).2 (H.adj.2 (Or.inl h2))
    rcases H.adj.1 hadj with h4 | h4
    · exact absurd (h3.trans (Le.parent h4)) h1
    · rcases (le_iff h4).1 h3 with h5 | h5
      · rw [← h5, h2] at h4
        have h6 : v = γ u := Option.some.inj h4
        exact ⟨u, by rw [← h6]; exact H.adj.2 (Or.inl h2), by rw [← h6, ← h5]⟩
      · exact absurd h5 h1
  rcases he u with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;> rcases he v with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
  · rw [huv, b2] at a2; exact absurd (Option.some.inj a2).symm hne
  · rw [huv, b2] at a2 a3; exact main v u b1 a2 a3
  · rw [← huv, a2] at b2 b3; exact main u v a1 b2 b3
  · exact absurd (by rw [← a2, ← b2, huv]) hne

/-- Rooting at the other end of an edge changes nothing elsewhere. -/
theorem reroot {q q' : V → Option V} {x y : V} (H : RT q x) (H' : RT q' y) (h : gr q = gr q') (hy : q y = some x)
    {v : V} (h1 : v ≠ x) (h2 : v ≠ y) : q' v = q v := by
  have hx : q' x = some y := by
    have : (gr q').Adj x y := h ▸ H.adj.2 (Or.inr hy)
    rcases H'.adj.1 this with h | h
    · exact h
    · rw [H'.root] at h; cases h
  have := H.induct (P := fun v => v = x ∨ v = y ∨ q' v = q v) (Or.inl rfl) (fun v u hv ih => ?_) v
  · tauto
  · by_cases hvy : v = y
    · exact Or.inr (Or.inl hvy)
    refine Or.inr (Or.inr ?_)
    have hadj : (gr q').Adj v u := h ▸ H.adj.2 (Or.inl hv)
    rcases H'.adj.1 hadj with h3 | h3
    · rw [h3, hv]
    · rcases ih with rfl | rfl | ih
      · rw [hx] at h3; exact absurd (Option.some.inj h3).symm hvy
      · rw [H'.root] at h3; cases h3
      · rw [ih] at h3; exact absurd (Le.parent h3) (H.not_le_parent hv)

theorem gr_pull {q : V → Option V} {o : V} (H : RT q o) (h : act γ (gr q) = gr q) : gr (pull γ q) = gr q := by
  ext u v
  rw [pull_adj H]; exact act_iff h u v

theorem exists_eqv {T : SimpleGraph V} (hT : T.IsTree) (h : act γ T = T) (hf : ∀ v, γ v ≠ v) :
    ∃ g : V → V, (∀ v, g (γ v) = γ (g v)) ∧ ∀ u v, T.Adj u v ↔ g u = v ∨ g v = u := by
  obtain ⟨x, hx, hxx⟩ := flipped hT h hf
  obtain ⟨q, H, rfl⟩ := exists_root hT x
  have hy : q (γ x) = some x := by
    rcases H.adj.1 hx with h | h
    · rw [H.root] at h; cases h
    · exact h
  have H' : RT (pull γ q) (γ x) := by
    have := pull_rt (σ := γ) H
    rwa [show γ.symm x = γ x by rw [Equiv.symm_apply_eq, hxx]] at this
  have hrr : ∀ v, v ≠ x → v ≠ γ x → pull γ q v = q v := fun v h1 h2 =>
    reroot H H' (gr_pull H h).symm hy h1 h2
  let g : V → V := fun v => (q v).getD (γ x)
  have g1 : ∀ {v u}, q v = some u → g v = u := fun {v u} e => by simp [g, e]
  have g0 : g x = γ x := by simp [g, H.root]
  refine ⟨g, fun v => ?_, fun u v => ?_⟩
  · by_cases h1 : v = x
    · rw [h1, g1 hy, g0, hxx]
    by_cases h2 : v = γ x
    · rw [h2, hxx, g0, g1 hy]
    obtain ⟨u, hu⟩ := H.exists_parent h1
    rw [g1 hu]
    refine g1 ?_
    have h3 := hrr v h1 h2
    rw [hu, pull_some] at h3; exact h3
  · rw [H.adj]
    constructor
    · rintro (h | h)
      · exact Or.inl (g1 h)
      · exact Or.inr (g1 h)
    · have : ∀ u v, g u = v → q u = some v ∨ q v = some u := by
        intro u v e
        by_cases h1 : u = x
        · rw [h1, g0] at e; rw [h1, ← e]; exact Or.inr hy
        · obtain ⟨w, hw⟩ := H.exists_parent h1
          rw [g1 hw] at e; rw [hw, e]; exact Or.inl rfl
      rintro (h | h)
      · exact this _ _ h
      · exact (this _ _ h).symm

/-- All trees. -/
def trees (V : Type) [Fintype V] : Finset (SimpleGraph V) := univ.filter fun T => T.IsTree

/-- A permutation without fixed points preserves few trees. -/
theorem fixed_free (hf : ∀ v, γ v ≠ v) :
    #((trees V).filter fun T => act γ T = T) ≤ Fintype.card V ^ #(reps γ) := by
  have hex : ∀ T : SimpleGraph V, ∃ g : V → V, T.IsTree ∧ act γ T = T → (∀ v, g (γ v) = γ (g v)) ∧
      ∀ u v, T.Adj u v ↔ g u = v ∨ g v = u := fun T => by
    by_cases h : T.IsTree ∧ act γ T = T
    · obtain ⟨g, hg⟩ := exists_eqv h.1 h.2 hf; exact ⟨g, fun _ => hg⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose g hg using hex
  have : Fintype.card V ^ #(reps γ) = #(univ : Finset (reps γ → V)) := by simp
  rw [this]
  refine Finset.card_le_card_of_injOn (fun T r => g T r) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro T hT T' hT' e
  obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hT)
  obtain ⟨a', b'⟩ := mem_filter.1 (mem_coe.1 hT')
  obtain ⟨h1, h2⟩ := hg T ⟨(mem_filter.1 a).2, b⟩
  obtain ⟨h1', h2'⟩ := hg T' ⟨(mem_filter.1 a').2, b'⟩
  have : g T = g T' := funext fun v => eqv_ext h1 h1' (fun r hr => congrFun e ⟨r, hr⟩) (hf v)
  ext u v
  rw [h2, h2', this]

end CubeTiling
