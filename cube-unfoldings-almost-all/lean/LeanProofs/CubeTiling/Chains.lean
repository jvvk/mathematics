import LeanProofs.CubeTiling.Joint

/-!
# Pendant chains (Section 3.2)

A pendant chain is `a - x - l` with `l` a leaf, `l` the only child of `x`, `x` the only child of `a`,
and `a` not the root. Linearly many exist in almost every tree.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {V : Type} [Fintype V]

structure Chn (q : V → Option V) (t : V × V × V) : Prop where
  px : q t.2.1 = some t.1
  ca : ∀ u, q u = some t.1 → u = t.2.1
  pl : q t.2.2 = some t.2.1
  cx : ∀ u, q u = some t.2.1 → u = t.2.2
  cl : ∀ u, q u ≠ some t.2.2
  pa : ∃ u, q t.1 = some u

/-- The vertices of a chain. -/
def tri (t : V × V × V) : Finset V := {t.1, t.2.1, t.2.2}

theorem mem_tri {t : V × V × V} {v : V} : v ∈ tri t ↔ v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by simp [tri]

namespace Chn
variable {q : V → Option V} {o : V} {t t' : V × V × V}

theorem ax (h : Chn q t) (H : RT q o) : t.1 ≠ t.2.1 := H.ne_parent h.px
theorem xl (h : Chn q t) (H : RT q o) : t.2.1 ≠ t.2.2 := H.ne_parent h.pl
theorem al (h : Chn q t) : t.1 ≠ t.2.2 := fun e => h.cl _ (e ▸ h.px)

theorem card (h : Chn q t) (H : RT q o) : #(tri t) = 3 := by
  rw [tri, Finset.card_insert_of_notMem, Finset.card_pair (h.xl H)]
  simp [h.ax H, h.al]

/-- The parent of the top is outside every chain. -/
theorem out (h : Chn q t) (h' : Chn q t') (H : RT q o) {u : V} (hu : q t.1 = some u) : u ∉ tri t' := by
  intro hm
  rcases mem_tri.1 hm with rfl | rfl | rfl
  · have e := h'.ca _ hu
    have h1 := h.px
    rw [e] at h1
    have h2 := h.pl
    rw [h'.cx _ h1] at h2
    exact h'.cl _ h2
  · have e := h'.cx _ hu
    have h1 := h.px
    rw [e] at h1; exact h'.cl _ h1
  · exact h'.cl _ hu

/-- A parent inside a chain. -/
theorem inside (h : Chn q t) {v u : V} (hu : q v = some u) (hm : u ∈ tri t) : v ∈ tri t := by
  rcases mem_tri.1 hm with rfl | rfl | rfl
  · exact mem_tri.2 (Or.inr (Or.inl (h.ca _ hu)))
  · exact mem_tri.2 (Or.inr (Or.inr (h.cx _ hu)))
  · exact absurd hu (h.cl _)

theorem ext_a (h : Chn q t) (h' : Chn q t') (e : t.1 = t'.1) : t = t' := by
  have e1 : t.2.1 = t'.2.1 := h'.ca _ (e ▸ h.px)
  have e2 : t.2.2 = t'.2.2 := h'.cx _ (e1 ▸ h.pl)
  exact Prod.ext e (Prod.ext e1 e2)

theorem ext_x (h : Chn q t) (h' : Chn q t') (e : t.2.1 = t'.2.1) : t = t' := by
  have := h.px
  rw [e, h'.px] at this
  exact h.ext_a h' (Option.some.inj this).symm

theorem ext_l (h : Chn q t) (h' : Chn q t') (e : t.2.2 = t'.2.2) : t = t' := by
  have := h.pl
  rw [e, h'.pl] at this
  exact h.ext_x h' (Option.some.inj this).symm

theorem a_ne_x (h : Chn q t) (h' : Chn q t') : t.1 ≠ t'.2.1 := fun e => by
  have h1 := h.px
  rw [e] at h1
  have h2 := h'.cx _ h1
  exact h'.cl _ (h2 ▸ h.pl)

theorem a_ne_l (h : Chn q t) (h' : Chn q t') : t.1 ≠ t'.2.2 := fun e => h'.cl _ (e ▸ h.px)
theorem x_ne_l (h : Chn q t) (h' : Chn q t') : t.2.1 ≠ t'.2.2 := fun e => h'.cl _ (e ▸ h.pl)

theorem disj (h : Chn q t) (h' : Chn q t') (hne : t ≠ t') : Disjoint (tri t) (tri t') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  rcases mem_tri.1 hv with e | e | e <;> rcases mem_tri.1 hv' with e' | e' | e' <;> rw [e] at e'
  · exact hne (h.ext_a h' e')
  · exact h.a_ne_x h' e'
  · exact h.a_ne_l h' e'
  · exact h'.a_ne_x h e'.symm
  · exact hne (h.ext_x h' e')
  · exact h.x_ne_l h' e'
  · exact h'.a_ne_l h e'.symm
  · exact h'.x_ne_l h e'.symm
  · exact hne (h.ext_l h' e')

end Chn

/-- Attach a chain to a tree on the other vertices. -/
def attach (t : V × V × V) (z : ((↥(tri t)ᶜ) → Option ↥(tri t)ᶜ) × ↥(tri t)ᶜ) (v : V) : Option V :=
  if v = t.1 then some z.2 else if v = t.2.1 then some t.1 else if v = t.2.2 then some t.2.1 else
    if h : v ∈ (tri t)ᶜ then (z.1 ⟨v, h⟩).map Subtype.val else none

section Attach
variable {t : V × V × V} (h1 : t.1 ≠ t.2.1) (h2 : t.2.1 ≠ t.2.2) (h3 : t.1 ≠ t.2.2)
  (z : ((↥(tri t)ᶜ) → Option ↥(tri t)ᶜ) × ↥(tri t)ᶜ)
include h1 h2 h3

theorem attach_a : attach t z t.1 = some z.2.1 := by simp [attach]
theorem attach_x : attach t z t.2.1 = some t.1 := by simp [attach, Ne.symm h1]
theorem attach_l : attach t z t.2.2 = some t.2.1 := by simp [attach, Ne.symm h2, Ne.symm h3]
omit h1 h2 h3 in
theorem attach_d (v : ↥(tri t)ᶜ) : attach t z v = (z.1 v).map Subtype.val := by
  have hv := v.2
  rw [Finset.mem_compl, mem_tri] at hv
  push Not at hv
  unfold attach
  rw [if_neg hv.1, if_neg hv.2.1, if_neg hv.2.2, dif_pos v.2]

theorem attach_rt {r : ↥(tri t)ᶜ} (H : RT z.1 r) : RT (attach t z) r ∧ Chn (attach t z) t := by
  have e1 := attach_a h1 h2 h3 z
  have e2 := attach_x h1 h2 h3 z
  have e3 := attach_l h1 h2 h3 z
  have hcase : ∀ v, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 ∨ ∃ d : ↥(tri t)ᶜ, v = d := fun v => by
    by_cases hv : v ∈ tri t
    · rcases mem_tri.1 hv with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨v, Finset.mem_compl.2 hv⟩, rfl⟩))
  have hd : ∀ d : ↥(tri t)ᶜ, ∀ u, attach t z d = some u → ∃ w, z.1 d = some w ∧ u = w := by
    intro d u hu
    rw [attach_d] at hu
    obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨w, hw, e.symm⟩
  have hout : ∀ d : ↥(tri t)ᶜ, d.1 ≠ t.1 ∧ d.1 ≠ t.2.1 ∧ d.1 ≠ t.2.2 := fun d => by
    have := d.2
    rw [Finset.mem_compl, mem_tri] at this
    push Not at this; exact this
  have acc : ∀ d : ↥(tri t)ᶜ, Acc (fun a b => attach t z b = some a) d.1 := by
    intro d
    induction d using H.acyc.induction with
    | _ d ih =>
      refine ⟨_, fun u hu => ?_⟩
      obtain ⟨w, hw, rfl⟩ := hd d u hu
      exact ih w hw
  have acca : Acc (fun a b => attach t z b = some a) t.1 := ⟨_, fun u hu => by
    rw [e1] at hu; cases hu; exact acc _⟩
  have accx : Acc (fun a b => attach t z b = some a) t.2.1 := ⟨_, fun u hu => by
    rw [e2] at hu; cases hu; exact acca⟩
  have accl : Acc (fun a b => attach t z b = some a) t.2.2 := ⟨_, fun u hu => by
    rw [e3] at hu; cases hu; exact accx⟩
  refine ⟨⟨⟨fun v => ?_⟩, by rw [attach_d, H.root]; rfl, fun v hv => ?_⟩, e2, fun u hu => ?_, e3, fun u hu => ?_,
    fun u hu => ?_, _, e1⟩
  · rcases hcase v with rfl | rfl | rfl | ⟨d, rfl⟩
    · exact acca
    · exact accx
    · exact accl
    · exact acc d
  · rcases hcase v with rfl | rfl | rfl | ⟨d, rfl⟩
    · rw [e1] at hv; cases hv
    · rw [e2] at hv; cases hv
    · rw [e3] at hv; cases hv
    · rw [attach_d, Option.map_eq_none_iff] at hv
      rw [H.uniq d hv]
  · rcases hcase u with rfl | rfl | rfl | ⟨d, rfl⟩
    · rw [e1] at hu; exact absurd (Option.some.inj hu) (hout _).1
    · rfl
    · rw [e3] at hu; exact absurd (Option.some.inj hu) (Ne.symm h1)
    · obtain ⟨w, -, e⟩ := hd d _ hu; exact absurd e.symm (hout w).1
  · rcases hcase u with rfl | rfl | rfl | ⟨d, rfl⟩
    · rw [e1] at hu; exact absurd (Option.some.inj hu) (hout _).2.1
    · rw [e2] at hu; exact absurd (Option.some.inj hu) h1
    · rfl
    · obtain ⟨w, -, e⟩ := hd d _ hu; exact absurd e.symm (hout w).2.1
  · rcases hcase u with rfl | rfl | rfl | ⟨d, rfl⟩
    · rw [e1] at hu; exact absurd (Option.some.inj hu) (hout _).2.2
    · rw [e2] at hu; exact absurd (Option.some.inj hu) h3
    · rw [e3] at hu; exact absurd (Option.some.inj hu) h2
    · obtain ⟨w, -, e⟩ := hd d _ hu; exact absurd e.symm (hout w).2.2

theorem chain_lower (hN : 4 ≤ Fintype.card V) :
    (Fintype.card V - 3) ^ (Fintype.card V - 3) ≤ #((rootedTrees V).filter fun q => Chn q t) := by
  have hc3 : #(tri t) = 3 := by
    rw [tri, Finset.card_insert_of_notMem, Finset.card_pair h2]; simp [h1, h3]
  have hc : #((tri t)ᶜ) = Fintype.card V - 3 := by rw [Finset.card_compl, hc3]
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (show 0 < #((tri t)ᶜ) by omega)
  haveI : Nonempty ↥(tri t)ᶜ := ⟨⟨d, hd⟩⟩
  have hcard : #((rootedTrees ↥(tri t)ᶜ) ×ˢ (univ : Finset ↥(tri t)ᶜ)) =
      (Fintype.card V - 3) ^ (Fintype.card V - 3) := by
    rw [Finset.card_product, card_rooted', Finset.card_univ, Fintype.card_coe, hc, ← pow_succ]
    congr 1; omega
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (attach t) ?_ ?_
  · intro z hz
    have m : z.1 ∈ rootedTrees ↥(tri t)ᶜ ↔ _ := mem_rooted'
    obtain ⟨r, H⟩ := m.1 (mem_product.1 (mem_coe.1 hz)).1
    obtain ⟨a, b⟩ := attach_rt h1 h2 h3 z H
    exact mem_coe.2 (mem_filter.2 ⟨mem_rooted.2 ⟨_, a⟩, b⟩)
  · intro z _ z' _ e
    refine Prod.ext (funext fun v => ?_) ?_
    · have := congrFun e v
      rw [attach_d, attach_d] at this
      exact Option.map_injective Subtype.val_injective this
    · have := congrFun e t.1
      rw [attach_a h1 h2 h3, attach_a h1 h2 h3] at this
      exact Subtype.ext (Option.some.inj this)

end Attach

/-- Two chains. -/
theorem chain_upper (hN : 7 ≤ Fintype.card V) {t t' : V × V × V} (hne : t ≠ t') :
    #((rootedTrees V).filter fun q => Chn q t ∧ Chn q t') ≤
      (Fintype.card V - 6) ^ (Fintype.card V - 5) := by
  rcases ((rootedTrees V).filter fun q => Chn q t ∧ Chn q t').eq_empty_or_nonempty with e | ⟨q0, hq0⟩
  · rw [e]; simp
  let D : Finset V := (tri t ∪ tri t')ᶜ
  have hc : #D = Fintype.card V - 6 := by
    obtain ⟨a, b, c⟩ := mem_filter.1 hq0
    obtain ⟨o, H⟩ := mem_rooted.1 a
    rw [Finset.card_compl, Finset.card_union_of_disjoint (b.disj c hne), b.card H, c.card H]
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (show 0 < #D by omega)
  haveI : Nonempty D := ⟨⟨d, hd⟩⟩
  have hcard : #((rootedTrees D) ×ˢ (univ : Finset D) ×ˢ (univ : Finset D)) =
      (Fintype.card V - 6) ^ (Fintype.card V - 5) := by
    rw [Finset.card_product, Finset.card_product, card_rooted', Finset.card_univ, Fintype.card_coe, hc,
      ← mul_assoc, ← pow_succ, ← pow_succ]
    congr 1; omega
  let par : (V → Option V) → V → D := fun q a =>
    if h : ∃ u ∈ D, q a = some u then ⟨h.choose, h.choose_spec.1⟩ else ⟨d, hd⟩
  have hpar : ∀ q a, (∃ u ∈ D, q a = some u) → q a = some (par q a).1 := fun q a h => by
    simp only [par, dif_pos h]; exact h.choose_spec.2
  have key : ∀ q ∈ (rootedTrees V).filter (fun q => Chn q t ∧ Chn q t'),
      (∃ u ∈ D, q t.1 = some u) ∧ (∃ u ∈ D, q t'.1 = some u) ∧
      (∀ v ∈ D, ∀ u, q v = some u → u ∈ D) := by
    intro q hq
    obtain ⟨a, b, c⟩ := mem_filter.1 hq
    obtain ⟨o, H⟩ := mem_rooted.1 a
    obtain ⟨u, hu⟩ := b.pa
    obtain ⟨u', hu'⟩ := c.pa
    refine ⟨⟨u, ?_, hu⟩, ⟨u', ?_, hu'⟩, fun v hv w hw => ?_⟩
    · rw [Finset.mem_compl, mem_union, not_or]; exact ⟨b.out b H hu, b.out c H hu⟩
    · rw [Finset.mem_compl, mem_union, not_or]; exact ⟨c.out b H hu', c.out c H hu'⟩
    · rw [Finset.mem_compl, mem_union, not_or] at hv ⊢
      exact ⟨fun h => hv.1 (b.inside hw h), fun h => hv.2 (c.inside hw h)⟩
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun q => (rs q D, par q t.1, par q t'.1)) ?_ ?_
  · intro q hq
    obtain ⟨k1, k2, k3⟩ := key q (mem_coe.1 hq)
    obtain ⟨a, b, c⟩ := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨o, H⟩ := mem_rooted.1 a
    have hoD : o ∈ D := by
      rw [Finset.mem_compl, mem_union, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases mem_tri.1 h with e | e | e
        · obtain ⟨u, -, hu⟩ := k1; rw [← e, H.root] at hu; cases hu
        · have := b.px; rw [← e, H.root] at this; cases this
        · have := b.pl; rw [← e, H.root] at this; cases this
      · rcases mem_tri.1 h with e | e | e
        · obtain ⟨u, -, hu⟩ := k2; rw [← e, H.root] at hu; cases hu
        · have := c.px; rw [← e, H.root] at this; cases this
        · have := c.pl; rw [← e, H.root] at this; cases this
    have m : rs q D ∈ rootedTrees D ↔ _ := mem_rooted'
    rw [Finset.mem_coe, mem_product, mem_product, m]
    refine ⟨⟨_, rs_rooted H.acyc hoD (fun x hx hne => ?_) fun u hu => ?_⟩, mem_univ _, mem_univ _⟩
    · obtain ⟨u, hu⟩ := H.exists_parent hne; exact ⟨u, k3 x hx u hu, hu⟩
    · rw [H.root] at hu; cases hu
  · intro q hq q' hq' e
    obtain ⟨k1, k2, k3⟩ := key q (mem_coe.1 hq)
    obtain ⟨l1, l2, l3⟩ := key q' (mem_coe.1 hq')
    obtain ⟨-, b, c⟩ := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨-, b', c'⟩ := mem_filter.1 (mem_coe.1 hq')
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    funext v
    by_cases hv : v ∈ D
    · cases a : q v with
      | some u =>
        have t1 : rs q' D ⟨v, hv⟩ = some ⟨u, k3 v hv u a⟩ := by rw [← e1]; exact rs_some.2 a
        exact (rs_some.1 t1).symm
      | none =>
        cases a' : q' v with
        | none => rfl
        | some u =>
          have t1 : rs q D ⟨v, hv⟩ = some ⟨u, l3 v hv u a'⟩ := by rw [e1]; exact rs_some.2 a'
          have := rs_some.1 t1
          dsimp only at this
          rw [a] at this; cases this
    · rw [Finset.mem_compl, not_not, mem_union, mem_tri, mem_tri] at hv
      rcases hv with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · rw [hpar q _ k1, hpar q' _ l1, e2]
      · rw [b.px, b'.px]
      · rw [b.pl, b'.pl]
      · rw [hpar q _ k2, hpar q' _ l2, e3]
      · rw [c.px, c'.px]
      · rw [c.pl, c'.pl]

end CubeTiling
