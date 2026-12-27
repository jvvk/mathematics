import LeanProofs.CubeTiling.Inst

/-!
# A typical tree with hidden partners is good with high probability
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset SimpleGraph RandomTree.Colour
open scoped Classical

theorem Grp.card_out {V : Type} [Fintype V] {m : ℕ} {p : V → Option V} {opp : V → V}
    {x l y q a b c : Fin m → V} (G : Grp p opp x l y q a b c) (hopp : IsPairing opp) :
    Fintype.card {v // Out x l y q v} + 4 * m = Fintype.card V := by
  let f : Fin 4 → Finset V := ![univ.image x, univ.image l, univ.image y, univ.image q]
  have h1 : #(univ.image x ∪ univ.image l ∪ univ.image y ∪ univ.image q) = 4 * m := by
    have d : ∀ f g : Fin m → V, (∀ i j, f i ≠ g j) → Disjoint (univ.image f) (univ.image g) :=
      fun f g h => Finset.disjoint_left.2 fun v hv hw => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        obtain ⟨j, -, e⟩ := mem_image.1 hw
        exact h i j e.symm
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ G.injx, Finset.card_image_of_injective _ G.injl,
      Finset.card_image_of_injective _ (G.injy hopp), Finset.card_image_of_injective _ (G.injq hopp),
      Finset.card_univ, Fintype.card_fin]
    · ring
    · exact d _ _ G.x_ne_l
    · exact Finset.disjoint_union_left.2 ⟨d _ _ G.x_ne_y, d _ _ G.l_ne_y⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d _ _ G.x_ne_q, d _ _ G.l_ne_q⟩,
        d _ _ (G.y_ne_q hopp)⟩
  have h2 : univ.image x ∪ univ.image l ∪ univ.image y ∪ univ.image q =
      univ.filter fun v => ¬ Out x l y q v := by
    ext v
    rw [mem_filter]
    simp only [mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (((⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩) | ⟨i, h⟩) g
      · exact (g i).1 h.symm
      · exact (g i).2.1 h.symm
      · exact (g i).2.2.1 h.symm
      · exact (g i).2.2.2 h.symm
    · intro g
      by_contra hcon
      simp only [not_or, not_exists] at hcon
      exact g fun i => ⟨fun h => hcon.1.1.1 i h.symm, fun h => hcon.1.1.2 i h.symm,
        fun h => hcon.1.2 i h.symm, fun h => hcon.2 i h.symm⟩
  rw [Fintype.card_subtype, ← h1, h2, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (Out x l y q)

theorem fixed {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : ∃ θ > (0 : ℝ), θ ≤ 1 ∧ ∀ K : ℕ, 1 ≤ K →
    ∃ β > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N0 : ℕ,
    ∀ (N m : ℕ) [NeZero N], N0 ≤ N → |4 * (m : ℝ) - r * N| ≤ θ * N →
      ∀ {V : Type} [Fintype V] {ι : Type} [Fintype ι] [DecidableEq ι]
      {p : V → Option V} {o : V} {opp : V → V} {x l y q a b c : Fin m → V}, Fintype.card V = N →
      RT p o → IsPairing opp → Legal opp (gr p) → Grp p opp x l y q a b c → Function.Injective a →
      Function.Injective b → Function.Injective c → NoThree p opp →
      ∀ (R : Rolling opp (gr p) ι), R.pos o = 0 →
      ∀ (S : Finset V) (Fl : V → Prop) (mm nc B1 B2 B3 : ℕ), Skel p opp S o Fl mm →
      Typical N p o opp R.axo S Fl K mm nc B1 B2 B3 θ β →
      prob (unif (Equiv.Perm (Fin m))) (fun τ => ¬ Good ι (2 * N) p (cj opp (mv y τ))) ≤ δ := by
  obtain ⟨ε, hε, hfin⟩ := finish hr0 hr1
  obtain ⟨θ, hθ, h1, h2, h3⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 5 * θ ≤ r ∧ 50 * θ ≤ ε :=
    ⟨min 1 (min (r / 5) (ε / 50)), by positivity, min_le_left _ _,
      by linarith [(min_le_right 1 (min (r / 5) (ε / 50))).trans (min_le_left _ _)],
      by linarith [(min_le_right 1 (min (r / 5) (ε / 50))).trans (min_le_right _ _)]⟩
  refine ⟨θ, hθ, h1, fun K hK => ?_⟩
  obtain ⟨β, hβ, N1, hout⟩ := outside (6 * K + 1) (6 * K) (48 * K ^ 2) (by omega) (by omega) hθ h2 hr1 h3
  refine ⟨β, hβ, fun δ hδ => ?_⟩
  obtain ⟨N2, hfin⟩ := hfin δ hδ
  refine ⟨max N1 N2, ?_⟩
  intro N m _ hN hm V _ ι _ _ p o opp x l y q a b c hcard H hopp hL G ha hb hc h3' R h0 S Fl mm nc B1 B2 B3 Y T
  have hW := G.card_out hopp
  rw [hcard] at hW
  let e : {v // Out x l y q v} → V := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have X := R.axes H hopp hL h0 h3' he
  have Z := R.signs H hopp hL h0 (e := e)
  obtain ⟨s, CG, E, Cp, bb, O⟩ := X.orderly Y Z hopp
    (fun w i => R.cvec_le H hL h0 (fun i => by convert X.heads i) (e w))
    ((R.cvec_inj H hopp hL h0).comp he) (fun w => by rw [R.axo_root H hL]; rfl)
    (fun a v u ha hs hv h => R.cancel H hopp hL h0 ha hs hv h) (by omega) T
  obtain ⟨t, ht, R0, k1, k2, k3⟩ := hout N m ((le_max_left _ _).trans hN) hm _ s CG E Cp bb O hW
  refine hfin N m ((le_max_right _ _).trans hN) hcard H hopp hL G ha hb hc R h0 t _ R0 ?_ ?_ k1 k2 k3
  · intro v w hv hw h
    exact congrArg Subtype.val (@ht ⟨v, hv⟩ ⟨w, hw⟩ h)
  · intro j
    simp only [mem_image, mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h⟩⟩

end CubeTiling
