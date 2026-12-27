import LeanProofs.CubeTiling.TreeProb
import LeanProofs.CubeTiling.Order2

/-!
# Restricting a tree to a set of vertices, and the number of large subtrees
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {V : Type} [Fintype V]

/-- The tree restricted to a set; edges leaving the set are forgotten. -/
def rs (q : V → Option V) (D : Finset V) : D → Option D := fun x =>
  (q x).bind fun u => if h : u ∈ D then some ⟨u, h⟩ else none

theorem rs_some {q : V → Option V} {D : Finset V} {x y : D} : rs q D x = some y ↔ q x = some y.1 := by
  unfold rs
  constructor
  · intro h
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h2 with h3
    rw [h1]; congr 1
    exact congrArg Subtype.val (Option.some.inj h2)
  · intro h
    rw [h]; simp

theorem rs_none {q : V → Option V} {D : Finset V} {x : D} :
    rs q D x = none ↔ ∀ u, q x = some u → u ∉ D := by
  constructor
  · intro h u hu hD
    have : rs q D x = some ⟨u, hD⟩ := rs_some.2 hu
    rw [h] at this; cases this
  · intro h
    cases e : rs q D x with
    | none => rfl
    | some y => exact absurd y.2 (h _ (rs_some.1 e))

theorem rs_rooted {q : V → Option V} (hq : Acyc q) {D : Finset V} {v : V} (hv : v ∈ D)
    (h1 : ∀ x ∈ D, x ≠ v → ∃ u ∈ D, q x = some u) (h2 : ∀ u, q v = some u → u ∉ D) :
    RT (rs q D) ⟨v, hv⟩ := by
  refine ⟨Subrelation.wf (fun {a b} h => rs_some.1 h) (InvImage.wf Subtype.val hq), rs_none.2 h2, ?_⟩
  intro x hx
  by_contra hne
  obtain ⟨u, hu, e⟩ := h1 x x.2 fun e => hne (Subtype.ext e)
  exact rs_none.1 hx u e hu

theorem mem_desc {p : V → Option V} {u v : V} : v ∈ desc p u ↔ Le p u v := by simp [desc]

theorem desc_child {q : V → Option V} {x u v : V} (h : q x = some u) (hu : u ∈ desc q v) :
    x ∈ desc q v := mem_desc.2 ((mem_desc.1 hu).trans (Le.parent h))

theorem mem_rooted' {W : Type} [Fintype W] [d : DecidableEq W] {q : W → Option W} :
    q ∈ rootedTrees W ↔ ∃ o, RT q o := by
  obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact mem_rooted

theorem card_rooted' {W : Type} [Fintype W] [d : DecidableEq W] [Nonempty W] :
    #(rootedTrees W) = Fintype.card W ^ (Fintype.card W - 1) := by
  obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact card_rooted

theorem subtree_fibre (D : Finset V) (h1 : 1 ≤ #D) (h2 : #D < Fintype.card V) :
    #(((rootedTrees V) ×ˢ (univ : Finset V)).filter fun z => desc z.1 z.2 = D) ≤
      #D ^ (#D - 1) * (Fintype.card V - #D) ^ (Fintype.card V - #D) := by
  have hc : #(Dᶜ) = Fintype.card V - #D := Finset.card_compl D
  obtain ⟨d, hd⟩ := Finset.card_pos.1 h1
  obtain ⟨d', hd'⟩ := Finset.card_pos.1 (show 0 < #(Dᶜ) by omega)
  haveI : Nonempty D := ⟨⟨d, hd⟩⟩
  haveI : Nonempty ↥(Dᶜ) := ⟨⟨d', hd'⟩⟩
  have key : ∀ z : (V → Option V) × V, z.1 ∈ rootedTrees V → desc z.1 z.2 = D →
      z.2 ∈ D ∧ (∀ x ∈ D, x ≠ z.2 → ∃ u ∈ D, z.1 x = some u) ∧ (∃ u ∈ Dᶜ, z.1 z.2 = some u) ∧
      (∀ x ∈ Dᶜ, ∀ u, z.1 x = some u → u ∈ Dᶜ) ∧ ∃ o ∈ Dᶜ, RT z.1 o := by
    rintro ⟨q, v⟩ hq hz
    dsimp only at hq hz ⊢
    obtain ⟨o, H⟩ := mem_rooted.1 hq
    have hvD : v ∈ D := hz ▸ mem_desc.2 (Le.refl v)
    have hvo : v ≠ o := by
      rintro rfl
      have : D = univ := by rw [← hz]; ext x; simp [mem_desc, H.root_le]
      rw [this, Finset.card_univ] at h2; omega
    refine ⟨hvD, fun x hx hne => ?_, ?_, fun x hx u hu => ?_, o, ?_, H⟩
    · rw [← hz, mem_desc] at hx
      have hxo : x ≠ o := by rintro rfl; exact hne (le_of_none H.root hx).symm
      obtain ⟨u, hu⟩ := H.exists_parent hxo
      refine ⟨u, ?_, hu⟩
      rw [← hz, mem_desc]
      exact ((le_iff hu).1 hx).resolve_left fun e => hne e.symm
    · obtain ⟨u, hu⟩ := H.exists_parent hvo
      refine ⟨u, ?_, hu⟩
      rw [Finset.mem_compl, ← hz, mem_desc]
      exact H.not_le_parent hu
    · rw [Finset.mem_compl] at hx ⊢
      exact fun hD => hx (hz ▸ desc_child hu (hz ▸ hD))
    · rw [Finset.mem_compl, ← hz, mem_desc]
      exact fun h => hvo (le_of_none H.root h)
  let f : (V → Option V) × V → (D → Option D) × (↥(Dᶜ) → Option ↥(Dᶜ)) × ↥(Dᶜ) := fun z =>
    (rs z.1 D, rs z.1 Dᶜ, if h : ∃ u ∈ Dᶜ, z.1 z.2 = some u then ⟨h.choose, h.choose_spec.1⟩ else ⟨d', hd'⟩)
  have hf3 : ∀ z : (V → Option V) × V, (∃ u ∈ Dᶜ, z.1 z.2 = some u) → z.1 z.2 = some (f z).2.2.1 := by
    intro z h
    simp only [f, dif_pos h]
    exact h.choose_spec.2
  have hcard : #((rootedTrees D) ×ˢ (rootedTrees ↥(Dᶜ)) ×ˢ (univ : Finset ↥(Dᶜ))) =
      #D ^ (#D - 1) * (Fintype.card V - #D) ^ (Fintype.card V - #D) := by
    rw [Finset.card_product, Finset.card_product, card_rooted', card_rooted', Finset.card_univ,
      Fintype.card_coe, Fintype.card_coe, hc, ← pow_succ]
    congr 2; omega
  rw [← hcard]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro z hz
    obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨k1, k2, ⟨u, k3, k3'⟩, k4, o, k5, H⟩ := key z (mem_product.1 h3).1 h4
    have m1 : (f z).1 ∈ rootedTrees D ↔ _ := mem_rooted'
    have m2 : (f z).2.1 ∈ rootedTrees ↥(Dᶜ) ↔ _ := mem_rooted'
    rw [Finset.mem_coe, mem_product, mem_product, m1, m2]
    refine ⟨⟨_, rs_rooted H.acyc k1 k2 ?_⟩, ⟨_, rs_rooted H.acyc k5 ?_ ?_⟩, mem_univ _⟩
    · intro w hw; rw [k3'] at hw; cases hw; exact Finset.mem_compl.1 k3
    · intro x hx hne
      obtain ⟨u, hu⟩ := H.exists_parent hne
      exact ⟨u, k4 x hx u hu, hu⟩
    · intro u hu; rw [H.root] at hu; cases hu
  · intro z hz z' hz' e
    obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨h3', h4'⟩ := mem_filter.1 (mem_coe.1 hz')
    obtain ⟨k1, k2, k3, k4, -⟩ := key z (mem_product.1 h3).1 h4
    obtain ⟨l1, l2, l3, l4, -⟩ := key z' (mem_product.1 h3').1 h4'
    have g1 := hf3 z k3
    have g2 := hf3 z' l3
    have e1 : rs z.1 D = rs z'.1 D := congrArg Prod.fst e
    have e2 : rs z.1 Dᶜ = rs z'.1 Dᶜ := congrArg (fun t => t.2.1) e
    rw [e] at g1
    have hv : z.2 = z'.2 := by
      by_contra hne
      obtain ⟨u, hu, hu'⟩ := l2 z.2 k1 hne
      have t1 : rs z.1 D ⟨z.2, k1⟩ = some ⟨u, hu⟩ := by rw [e1]; exact rs_some.2 hu'
      have t2 := rs_some.1 t1
      dsimp only at t2
      rw [g1] at t2
      exact Finset.mem_compl.1 (f z').2.2.2 (Option.some.inj t2 ▸ hu)
    refine Prod.ext (funext fun x => ?_) hv
    by_cases hx : x ∈ D
    · by_cases hxv : x = z.2
      · rw [hxv, g1]; rw [hv, g2]
      · obtain ⟨u, hu, hu'⟩ := k2 x hx hxv
        have t1 : rs z'.1 D ⟨x, hx⟩ = some ⟨u, hu⟩ := by rw [← e1]; exact rs_some.2 hu'
        rw [hu', rs_some.1 t1]
    · have hx' : x ∈ Dᶜ := Finset.mem_compl.2 hx
      cases a : z.1 x with
      | some u =>
        have t1 : rs z'.1 Dᶜ ⟨x, hx'⟩ = some ⟨u, k4 x hx' u a⟩ := by rw [← e2]; exact rs_some.2 a
        exact (rs_some.1 t1).symm
      | none =>
        cases b : z'.1 x with
        | none => rfl
        | some u =>
          have t1 : rs z.1 Dᶜ ⟨x, hx'⟩ = some ⟨u, l4 x hx' u b⟩ := by rw [e2]; exact rs_some.2 b
          have := rs_some.1 t1
          dsimp only at this
          rw [a] at this; cases this

/-- The number of pairs (tree, vertex with exactly `h` descendants). -/
theorem subtree_count {h : ℕ} (h1 : 1 ≤ h) (h2 : h < Fintype.card V) :
    ∑ q ∈ rootedTrees V, #(univ.filter fun v => #(desc q v) = h) ≤
      (Fintype.card V).choose h * (h ^ (h - 1) * (Fintype.card V - h) ^ (Fintype.card V - h)) := by
  have e1 : ∑ q ∈ rootedTrees V, #(univ.filter fun v => #(desc q v) = h) =
      #(((rootedTrees V) ×ˢ (univ : Finset V)).filter fun z => #(desc z.1 z.2) = h) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_product]
  have e2 := Finset.card_eq_sum_card_fiberwise (f := fun z : (V → Option V) × V => desc z.1 z.2)
    (s := ((rootedTrees V) ×ˢ (univ : Finset V)).filter fun z => #(desc z.1 z.2) = h)
    (t := powersetCard h (univ : Finset V)) (fun z hz => mem_coe.2 (mem_powersetCard.2
      ⟨Finset.subset_univ _, (mem_filter.1 (mem_coe.1 hz)).2⟩))
  rw [e1, e2]
  refine (Finset.sum_le_card_nsmul _ _ (h ^ (h - 1) * (Fintype.card V - h) ^ (Fintype.card V - h))
    fun D hD => ?_).trans (le_of_eq ?_)
  · have hD' := (mem_powersetCard.1 hD).2
    subst hD'
    refine le_trans (Finset.card_le_card fun z hz => ?_) (subtree_fibre D h1 h2)
    obtain ⟨a, b⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨(mem_filter.1 a).1, b⟩
  · rw [Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

end CubeTiling
