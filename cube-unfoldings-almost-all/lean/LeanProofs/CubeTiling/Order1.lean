import LeanProofs.CubeTiling.Rooted
import LeanProofs.CubeTiling.State

/-!
# Cells that become placed with one variable (Section 11.2)

`Axes` collects what is used about the tree: `ax z` is the variable of the edge into `z` (the root
variable for the root), and `c w` is the coefficient vector of the cell `e w`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset
open scoped Classical

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]

structure Axes (p : V → Option V) (o : V) (opp : V → V) (ax : V → I) (e : W → V) (c : W → I → ℤ) :
    Prop where
  tree : RT p o
  inj : Function.Injective e
  mem : ∀ A w, In A (c w) ↔ ∀ z, Le p z (e w) → ax z ∈ A
  sub : ∀ A w w', In A (c w - c w') ↔ ∀ z, ¬ (Le p z (e w) ↔ Le p z (e w')) → ax z ∈ A
  ne : ∀ i w w', c w i ≠ c w' i → ∃ z, ax z = i ∧ ¬ (Le p z (e w) ↔ Le p z (e w'))
  heads : ∀ i, #(univ.filter fun z => ax z = i) ≤ 6
  copy : ∀ v, Le p (opp v) v → ∃ z, Le p z v ∧ z ≠ v ∧ ax z = ax v
  seeds : ∀ v w, ax v = ax w → ¬ Le p (opp v) v → ¬ Le p (opp w) w → v = w ∨ v = opp w

/-- The deepest ancestor with a property. -/
theorem RT.deepest {p : V → Option V} {o : V} (H : RT p o) (P : V → Prop) (w : V)
    (h : ∃ z, Le p z w ∧ P z) : ∃ t, Le p t w ∧ P t ∧ ∀ z, Le p t z → Le p z w → z ≠ t → ¬ P z := by
  revert h
  refine H.induct (P := fun w => (∃ z, Le p z w ∧ P z) → ∃ t, Le p t w ∧ P t ∧
    ∀ z, Le p t z → Le p z w → z ≠ t → ¬ P z) ?_ ?_ w
  · rintro ⟨z, hz, hP⟩
    have := le_of_none H.root hz; subst this
    exact ⟨z, hz, hP, fun z' _ h2 h3 => absurd (le_of_none H.root h2) h3⟩
  · rintro v u h ih ⟨z, hz, hP⟩
    by_cases hv : P v
    · exact ⟨v, Le.refl _, hv, fun z' h1 h2 h3 => absurd (H.antisymm h2 h1) h3⟩
    · have hzu : Le p z u := ((le_iff h).1 hz).resolve_left fun e => hv (e ▸ hP)
      obtain ⟨t, h1, h2, h3⟩ := ih ⟨z, hzu, hP⟩
      refine ⟨t, h1.trans (Le.parent h), h2, fun z' g1 g2 g3 => ?_⟩
      rcases (le_iff h).1 g2 with rfl | g
      · exact hv
      · exact h3 z' g1 g g3

/-- All vertices between `t` and `w`, without `t`, have their variable in `A`. -/
def Btw (p : V → Option V) (ax : V → I) (A : Finset I) (t w : V) : Prop :=
  Le p t w ∧ ∀ z, Le p t z → Le p z w → z ≠ t → ax z ∈ A

namespace Axes
variable {p : V → Option V} {o : V} {opp : V → V} {ax : V → I} {e : W → V} {c : W → I → ℤ}
  (X : Axes p o opp ax e c)
include X

theorem mem_grp {A : Finset I} {i : I} {w : W} (h : w ∈ grp c A i) :
    ∃ u, ax u = i ∧ Btw p ax (insert i A) u (e w) := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 h
  have h1' := (X.mem _ _).1 (mem_placed.1 h1)
  have h2' : ¬ In A (c w) := fun h => h2 (mem_placed.2 h)
  rw [X.mem] at h2'
  push Not at h2'
  obtain ⟨z, hz, hzA⟩ := h2'
  exact ⟨z, (Finset.mem_insert.1 (h1' z hz)).resolve_right hzA, hz, fun y _ hy _ => h1' y hy⟩

/-- The cells placed by `i`. -/
theorem grp_le {A : Finset I} {i : I} (C : V → Finset V)
    (hC : ∀ t w, ax t = i → Btw p ax (insert i A) t w → w ∈ C t) :
    #(grp c A i) ≤ ∑ u ∈ univ.filter (fun u => ax u = i), #(C u) := by
  have h1 : (grp c A i).image e ⊆ (univ.filter fun u => ax u = i).biUnion C := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    obtain ⟨u, hu, h⟩ := X.mem_grp hw
    exact mem_biUnion.2 ⟨u, by simp [hu], hC u _ hu h⟩
  rw [← Finset.card_image_of_injective _ X.inj]
  exact (Finset.card_le_card h1).trans Finset.card_biUnion_le

theorem grp_le' {A : Finset I} {i : I} (C : V → Finset V) {m : ℕ}
    (hC : ∀ t w, ax t = i → Btw p ax (insert i A) t w → w ∈ C t)
    (hm : ∀ t, ax t = i → #(C t) ≤ m) : #(grp c A i) ≤ 6 * m := by
  refine (X.grp_le C hC).trans ((Finset.sum_le_card_nsmul _ _ m fun u hu =>
    hm u (mem_filter.1 hu).2).trans ?_)
  rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (X.heads i)

/-- For a cell `w` that stays unplaced, the partners in `prs`. -/
theorem partners {A : Finset I} {i : I} (C : V → Finset V)
    (hC : ∀ t w, (ax t = i ∨ ax t ∉ insert i A) → Btw p ax (insert i A) t w → w ∈ C t) (w : W)
    (hw : ¬ In (insert i A) (c w)) : ∃ t, ax t ∉ insert i A ∧ ∀ w', In (insert i A) (c w - c w') →
      (e w ∈ C t ∧ e w' ∈ C t) ∧ ∀ u, ax u = i → Le p u (e w) → ¬ Le p u (e w') → e w ∈ C u := by
  rw [X.mem] at hw
  push Not at hw
  obtain ⟨t, h1, h2, h3⟩ := X.tree.deepest (fun z => ax z ∉ insert i A) (e w) hw
  refine ⟨t, h2, fun w' hw' => ?_⟩
  rw [X.sub] at hw'
  have sep : ∀ z, ax z ∉ insert i A → (Le p z (e w) ↔ Le p z (e w')) := fun z hz =>
    by_contra fun h => hz (hw' z h)
  have b1 : Btw p ax (insert i A) t (e w) := ⟨h1, fun z g1 g2 g3 => not_not.1 (h3 z g1 g2 g3)⟩
  refine ⟨⟨hC t _ (Or.inr h2) b1, hC t _ (Or.inr h2) ⟨(sep t h2).1 h1, fun z g1 g2 g3 => ?_⟩⟩,
    fun u hu g1 g2 => hC u _ (Or.inl hu) ⟨g1, fun z g3 g4 g5 => ?_⟩⟩
  · by_contra hz
    exact h3 z g1 ((sep z hz).2 g2) g3 hz
  · have htu : Le p t u := (g1.total h1).resolve_left fun h => g2 (h.trans ((sep t h2).1 h1))
    refine b1.2 z (htu.trans g3) g4 fun e => g5 ?_
    rw [e] at g3 ⊢; exact X.tree.antisymm htu g3

theorem prs_le {A : Finset I} {i : I} (C : V → Finset V) {m : ℕ}
    (hC : ∀ t w, (ax t = i ∨ ax t ∉ insert i A) → Btw p ax (insert i A) t w → w ∈ C t)
    (hm : ∀ t, (ax t = i ∨ ax t ∉ insert i A) → #(C t) ≤ m) : #(prs c A i) ≤ 48 * m ^ 2 := by
  have hg := X.grp_le' C (fun t w h => hC t w (Or.inl h)) fun t h => hm t (Or.inl h)
  let D : Finset W := univ.filter fun w => ∃ u, ax u = i ∧ e w ∈ C u
  have hD : #D ≤ 6 * m := by
    have h1 : D.image e ⊆ (univ.filter fun u => ax u = i).biUnion C := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      obtain ⟨u, hu, h⟩ := (mem_filter.1 hw).2
      exact mem_biUnion.2 ⟨u, by simp [hu], h⟩
    rw [← Finset.card_image_of_injective _ X.inj]
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ m fun u hu =>
      hm u (Or.inl (mem_filter.1 hu).2)).trans (Nat.mul_le_mul_right _ (X.heads i)))
  let F : W → Finset W := fun w => univ.filter fun w' => ¬ In (insert i A) (c w) ∧
    In (insert i A) (c w - c w')
  have hF : ∀ w, #(F w) ≤ m := by
    intro w
    by_cases hw : In (insert i A) (c w)
    · have : F w = ∅ := Finset.filter_eq_empty_iff.2 fun w' _ h => h.1 hw
      rw [this]; simp
    · obtain ⟨t, ht, h⟩ := X.partners C hC w hw
      rw [← Finset.card_image_of_injective _ X.inj]
      refine (Finset.card_le_card fun v hv => ?_).trans (hm t (Or.inr ht))
      obtain ⟨w', hw', rfl⟩ := mem_image.1 hv
      exact (h w' (mem_filter.1 hw').2.2).1.2
  let P : Finset (W × W) := D.biUnion fun w => (F w).image fun w' => (w, w')
  have hP : #P ≤ 6 * m * m := (Finset.card_biUnion_le_card_mul _ _ m fun w _ =>
    Finset.card_image_le.trans (hF w)).trans (Nat.mul_le_mul_right _ hD)
  have hsub : prs c A i ⊆ (grp c A i ×ˢ grp c A i) ∪ (P ∪ P.image Prod.swap) := by
    rintro ⟨w, w'⟩ h
    obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 h
    simp only at h1 h2 h3 h4
    by_cases hw : In (insert i A) (c w)
    · have hw' : In (insert i A) (c w') := h1.symm.of_sub hw
      exact mem_union_left _ (mem_product.2 ⟨mem_sdiff.2 ⟨mem_placed.2 hw, fun h => h3 (mem_placed.1 h)⟩,
        mem_sdiff.2 ⟨mem_placed.2 hw', fun h => h4 (mem_placed.1 h)⟩⟩)
    · have hw' : ¬ In (insert i A) (c w') := fun h => hw (h1.of_sub h)
      refine mem_union_right _ ?_
      obtain ⟨u, hu, hsep⟩ := X.ne i w w' h2
      by_cases hle : Le p u (e w)
      · have hnle : ¬ Le p u (e w') := fun h => hsep ⟨fun _ => h, fun _ => hle⟩
        obtain ⟨t, -, ht⟩ := X.partners C hC w hw
        refine mem_union_left _ (mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, u, hu,
          (ht w' h1).2 u hu hle hnle⟩, mem_image.2 ⟨w', mem_filter.2 ⟨mem_univ _, hw, h1⟩, rfl⟩⟩)
      · have hle' : Le p u (e w') := by_contra fun h => hsep ⟨fun h' => absurd h' hle, fun h' => absurd h' h⟩
        obtain ⟨t, -, ht⟩ := X.partners C hC w' hw'
        refine mem_union_right _ (mem_image.2 ⟨(w', w), mem_biUnion.2 ⟨w', mem_filter.2 ⟨mem_univ _, u, hu,
          (ht w h1.symm).2 u hu hle' hle⟩, mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, hw', h1.symm⟩, rfl⟩⟩, rfl⟩)
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_product] at h1
  have h2 : #(P.image Prod.swap) ≤ #P := Finset.card_image_le
  have h3 := Nat.mul_le_mul hg hg
  nlinarith

end Axes
end CubeTiling
