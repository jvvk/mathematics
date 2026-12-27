import LeanProofs.CubeTiling.BatchStep

/-!
# The state after a batch
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {ι W : Type} [Fintype ι] [Fintype W]
variable {N : ℕ} [NeZero N] {c : W → ι → ℤ} {s : W × W → ℤ} {CG : Finset (W × W)} {A Ib : Finset ι}
  {K0 K1 : ℕ} {t : ι → ZMod N}

/-- The new assigned set and the new values. -/
def newA (A : Finset ι) {p : ι → Prop} (M : Finset ({i // p i} × ZMod N)) : Finset ι :=
  A ∪ univ.filter fun i => ∃ q ∈ M, q.1.1 = i

def newt (t : ι → ZMod N) {p : ι → Prop} (M : Finset ({i // p i} × ZMod N)) (i : ι) : ZMod N :=
  if h : ∃ q ∈ M, q.1.1 = i then h.choose.2 else t i

theorem mem_newA {p : ι → Prop} {M : Finset ({i // p i} × ZMod N)} {i : ι} (hi : i ∉ A) :
    i ∈ newA A M ↔ ∃ q ∈ M, q.1.1 = i := by simp [newA, hi]

theorem newt_mem {p : ι → Prop} {M : Finset ({i // p i} × ZMod N)} (hM : Functional M)
    {q : {i // p i} × ZMod N} (hq : q ∈ M) : newt t M q.1.1 = q.2 := by
  have h : ∃ r ∈ M, r.1.1 = q.1.1 := ⟨q, hq, rfl⟩
  have h1 := h.choose_spec
  have : h.choose = q := hM _ h1.1 _ hq (Subtype.ext h1.2)
  unfold newt; rw [dif_pos h, this]

theorem newt_not {p : ι → Prop} {M : Finset ({i // p i} × ZMod N)} {i : ι}
    (h : ¬ ∃ q ∈ M, q.1.1 = i) : newt t M i = t i := dif_neg h

/-- What the matching provides. -/
structure Matched (hB : BatchOK c s CG A Ib K0 K1) (hS : St c A t) (Q : Finset (ZMod N))
    (M : Finset ({i // Act c A Ib i} × ZMod N)) : Prop where
  fn : Functional M
  perm : ∀ q ∈ M, (hB.data hS).Perm Q (BatchOK.bad t c A Ib) q
  disj : ∀ p ∈ M, ∀ q ∈ M, ∀ v u, (hB.data hS).own v = p.1 → (hB.data hS).own u = q.1 →
    ev ((hB.data hS).x v) p.2 = ev ((hB.data hS).x u) q.2 → v = u

variable {hB : BatchOK c s CG A Ib K0 K1} {hS : St c A t} {Q : Finset (ZMod N)}
  {M : Finset ({i // Act c A Ib i} × ZMod N)}

namespace Matched

theorem oldt (H : Matched hB hS Q M) {i : ι} (hi : i ∈ A) : newt t M i = t i :=
  newt_not fun ⟨q, _, h⟩ => hB.disj i (h ▸ q.1.2.1) hi

theorem sub (_H : Matched hB hS Q M) : newA A M ⊆ A ∪ Ib :=
  union_subset_union_right fun i hi => by
    obtain ⟨q, _, h⟩ := (mem_filter.1 hi).2; exact h ▸ q.1.2.1

theorem new_val (H : Matched hB hS Q M) (v : Vb c A Ib) (hv : In (newA A M) (c v.1)) :
    ∃ z, (hB.own v, z) ∈ M ∧ val (newt t M) (c v.1) = ev ((hB.data hS).x v) z := by
  have h1 : (hB.own v).1 ∈ newA A M := by_contra fun h => grp_ne (hB.hown v) (hv _ h)
  obtain ⟨q, hq, h2⟩ := (mem_newA (hB.hIA _)).1 h1
  have h3 : hB.own v = q.1 := Subtype.ext h2.symm
  refine ⟨q.2, by rw [h3]; exact hq, ?_⟩
  rw [hB.val_ev hS v _ fun i hi => H.oldt hi, h3, newt_mem H.fn hq]

theorem loc (H : Matched hB hS Q M) (w : W) (h1 : In (newA A M) (c w)) (h2 : ¬ In A (c w)) :
    val (newt t M) (c w) ∈ Q := by
  obtain ⟨z, h3, h4⟩ := H.new_val ⟨w, h1.mono H.sub, h2⟩ h1
  simp only at h4
  rw [h4]
  exact (H.perm _ h3).2.1 _ rfl

theorem old_val (H : Matched hB hS Q M) {f : ι → ℤ} (hf : In A f) : val (newt t M) f = val t f :=
  val_congr fun i hi => H.oldt (by_contra fun h => hi (hf i h))

theorem mixed (H : Matched hB hS Q M) (hfree : ∀ w, In A (c w) → val t (c w) ∉ Q) (w w' : W)
    (h : In (newA A M) (c w - c w')) (h1 : ¬ In A (c w)) (h2 : In A (c w')) :
    val (newt t M) (c w) ≠ val (newt t M) (c w') := by
  intro heq
  refine hfree w' h2 ?_
  rw [← H.old_val h2, ← heq]
  exact H.loc w (h.of_sub (h2.mono subset_union_left)) h1

/-- Two cells that are placed by unassigned variables. -/
theorem unassigned (H : Matched hB hS Q M) (w w' : W) (h : In (newA A M) (c w - c w'))
    (h0 : ¬ In A (c w - c w')) (h1 : ¬ In A (c w)) (h2 : ¬ In A (c w')) (h3 : ¬ In (newA A M) (c w))
    (h4 : ¬ In (newA A M) (c w')) (h5 : In (A ∪ Ib) (c w)) (h6 : In (A ∪ Ib) (c w')) : False := by
  have nv : ∀ v : Vb c A Ib, ¬ In (newA A M) (c v.1) → (hB.own v).1 ∉ newA A M := fun v hv hin =>
    hv ((grp_in (hB.hown v)).1.mono (Finset.insert_subset hin subset_union_left))
  let v : Vb c A Ib := ⟨w, h5, h1⟩
  let u : Vb c A Ib := ⟨w', h6, h2⟩
  have e1 := h _ (nv v h3)
  by_cases h7 : hB.own v = hB.own u
  · exact h0 (insert_in (i := (hB.own v).1) ((grp_in (hB.hown v)).1.sub (grp_in (hB.own_grp h7)).1) e1)
  · have : c w' (hB.own v).1 = 0 := (grp_in (hB.hown u)).1.insert_ne (hB.hIA _)
      fun h' => h7 (Subtype.ext h')
    simp only [Pi.sub_apply, this, sub_zero] at e1
    exact grp_ne (hB.hown v) e1

/-- Two cells that are not placed by the batch. -/
theorem outer (H : Matched hB hS Q M) (w w' : W) (h : In (newA A M) (c w - c w'))
    (h0 : ¬ In A (c w - c w')) (h5 : ¬ In (A ∪ Ib) (c w)) (h6 : ¬ In (A ∪ Ib) (c w')) :
    val (newt t M) (c w) ≠ val (newt t M) (c w') := by
  obtain ⟨i, hi, h7⟩ := hB.pair w w' h5 h6 (h.mono H.sub) h0
  have h8 : (c w - c w') i ≠ 0 := fun h' => h0 (insert_in h7 h')
  have h9 : i ∈ newA A M := by_contra fun h' => h8 (h i h')
  obtain ⟨q, hq, h10⟩ := (mem_newA (hB.disj i hi)).1 h9
  intro heq
  have h11 := val_insert h7 (hB.disj i hi) (fun j hj => H.oldt hj) (hS.zero i (hB.disj i hi))
  rw [val_sub, heq, sub_self, val_sub] at h11
  subst h10
  rw [newt_mem H.fn hq] at h11
  refine (H.perm q hq).1 (mem_biUnion.2 ⟨(w, w'), mem_filter.2 ⟨mem_univ _, h5, h6, h7,
    fun h' => h8 (by simp [h'])⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
  simp only [Pi.sub_apply] at h11
  linear_combination -h11

theorem state (H : Matched hB hS Q M) (hfree : ∀ w, In A (c w) → val t (c w) ∉ Q) :
    St c (newA A M) (newt t M) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [newt_not fun h => hi (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))]
    exact hS.zero i fun h => hi (mem_union_left _ h)
  intro w w' hne h
  by_cases h0 : In A (c w - c w')
  · have := hS.inj w w' hne h0
    rw [← sub_ne_zero, ← val_sub] at this ⊢
    rwa [H.old_val h0]
  by_cases h1 : In A (c w)
  · by_cases h2 : In A (c w')
    · exact absurd (h1.sub h2) h0
    · exact (H.mixed hfree w' w h.symm h2 h1).symm
  by_cases h2 : In A (c w')
  · exact H.mixed hfree w w' h h1 h2
  by_cases h3 : In (newA A M) (c w)
  · have h4 : In (newA A M) (c w') := h.symm.of_sub h3
    obtain ⟨z, g1, g2⟩ := H.new_val ⟨w, h3.mono H.sub, h1⟩ h3
    obtain ⟨z', g3, g4⟩ := H.new_val ⟨w', h4.mono H.sub, h2⟩ h4
    intro heq
    simp only at g2 g4
    rw [g2, g4] at heq
    exact hne (congrArg Subtype.val (H.disj _ g1 _ g3 _ _ rfl rfl heq))
  · have h4 : ¬ In (newA A M) (c w') := fun h4 => h3 (h.of_sub h4)
    by_cases h5 : In (A ∪ Ib) (c w)
    · exact (H.unassigned w w' h h0 h1 h2 h3 h4 h5 ((h.mono H.sub).symm.of_sub h5)).elim
    · exact H.outer w w' h h0 h5 fun h6 => h5 ((h.mono H.sub).of_sub h6)

theorem missed (H : Matched hB hS Q M) :
    #(Ib.filter fun i => i ∉ newA A M ∧ (grp c A i).Nonempty) + #M ≤
      Fintype.card {i // Act c A Ib i} := by
  have hinj : Set.InjOn (fun q : {i // Act c A Ib i} × ZMod N => q.1) M :=
    fun q hq r hr h => H.fn q hq r hr h
  rw [← Finset.card_image_of_injOn hinj]
  have h2 : #(Ib.filter fun i => i ∉ newA A M ∧ (grp c A i).Nonempty) ≤
      #(univ \ M.image fun q : {i // Act c A Ib i} × ZMod N => q.1) := by
    rw [← Finset.card_map (Function.Embedding.subtype (Act c A Ib))]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨g1, g2, g3⟩ := mem_filter.1 hi
    refine mem_map.2 ⟨⟨i, g1, g3⟩, mem_sdiff.2 ⟨mem_univ _, fun h => g2 ?_⟩, rfl⟩
    obtain ⟨q, hq, h'⟩ := mem_image.1 h
    exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, q, hq, congrArg Subtype.val h'⟩)
  have h3 := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (M.image fun q : {i // Act c A Ib i} × ZMod N => q.1))
  rw [Finset.card_univ] at h3
  omega

theorem coll_le (H : Matched hB hS Q M) :
    (#(coll (dd c s CG) (newA A M) (newt t M)) : ℝ) ≤
      #(coll (dd c s CG) A t) + cost (dd c s CG) A t M := by
  have h1 : coll (dd c s CG) (newA A M) (newt t M) ⊆ coll (dd c s CG) A t ∪
      univ.filter (Hit (dd c s CG) A t M) := by
    intro δ hδ
    obtain ⟨h1, h2⟩ := mem_filter.1 hδ
    have h1' := (mem_filter.1 h1).2
    by_cases h3 : In A (dd c s CG δ)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h3⟩, by rwa [H.old_val h3] at h2⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, h3, newt t M, fun i hi => H.oldt hi,
        fun i hi hdi => ?_, h2⟩)
      have h9 : i ∈ newA A M := by_contra fun h' => hdi (h1' i h')
      obtain ⟨q, hq, h10⟩ := (mem_newA hi).1 h9
      subst h10
      exact ⟨q.1.2, by rw [newt_mem H.fn hq]; exact hq⟩
  unfold cost
  exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)

end Matched


/-- **Lemma 10.5 for the labelling.** -/
theorem batch_step (K0 K1 : ℕ) (hK : 1 ≤ K0) {α0 ξ : ℝ} (hα0 : 0 < α0) (hξ : 0 < ξ) :
    ∃ ω > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N →
      ∀ {ι W : Type} [Fintype ι] [Fintype W] (c : W → ι → ℤ) (s : W × W → ℤ) (CG : Finset (W × W))
        (A Ib : Finset ι) (t : ι → ZMod N) (Q : Finset (ZMod N)) (α : ℝ),
        (∀ w i, |c w i| ≤ 6) → (∀ q i, |dd c s CG q i| ≤ 24) → BatchOK c s CG A Ib K0 K1 →
        St c A t → α0 ≤ α → α ≤ 1 → Spread Q α ω (2 * K0) →
        (∀ w, In A (c w) → val t (c w) ∉ Q) →
        (#(placed c (A ∪ Ib) \ placed c A) : ℝ) ≤ α * N →
        (#(univ.filter fun q : CG × CG => dd c s CG q = 0) : ℝ) ≤ β * N ^ 2 →
        (#(coll (dd c s CG) A t) : ℝ) ≤ β * N ^ 2 →
        ∃ (A' : Finset ι) (t' : ι → ZMod N), A ⊆ A' ∧ A' ⊆ A ∪ Ib ∧ St c A' t' ∧
          (∀ i ∈ A, t' i = t i) ∧ (∀ w, In A' (c w) → ¬ In A (c w) → val t' (c w) ∈ Q) ∧
          (#(Ib.filter fun i => i ∉ A' ∧ (grp c A i).Nonempty) : ℝ) ≤ ξ * N ∧
          (#(coll (dd c s CG) A' t') : ℝ) ≤
            #(coll (dd c s CG) A t) + C * (24 * (#CG : ℝ) ^ 2 / N + 1) := by
  obtain ⟨ω, hω, β, hβ, C, hC, N0, H⟩ := batch K0 (12 * K1) hK hα0 hξ
  refine ⟨ω, hω, β / 2, by positivity, C, hC, N0, ?_⟩
  intro N _ hN ι W _ _ c s CG A Ib t Q α hc hd hB hS hα hα1 hQ hfree htot heq hcoll
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have heqp : (#(hB.data hS).eqPairs : ℝ) ≤ β * N ^ 2 := by
    have h3 : (#(hB.data hS).eqPairs : ℝ) ≤ #(univ.filter fun q : CG × CG => dd c s CG q = 0) +
        #(coll (dd c s CG) A t) := by exact_mod_cast hB.eqPairs_le hS
    linarith
  have hVc : (Fintype.card (Vb c A Ib) : ℝ) ≤ α * N := by
    refine le_trans (le_of_eq ?_) htot
    rw [Fintype.card_subtype]
    congr 2
    ext w; simp [placed]
  have hrate : ∀ M : Finset ({i // Act c A Ib i} × ZMod N), Functional M →
      ∑ q : {i // Act c A Ib i} × ZMod N, (if ∃ z, (q.1, z) ∈ M then 0 else
        cost (dd c s CG) A t (insert q M) - cost (dd c s CG) A t M) ≤
          24 * (#CG : ℝ) ^ 2 / N * N := by
    intro M hM
    refine (cost_rate hd (fun i hi => hB.disj i hi.1) M hM).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_coe]; push_cast; field_simp
  have hsurj : ∀ i, ∃ v, (hB.data hS).own v = i := fun i => by
    obtain ⟨w, hw⟩ := i.2.2
    have hv : In (A ∪ Ib) (c w) ∧ ¬ In A (c w) := ⟨(grp_in hw).1.mono
      (Finset.insert_subset (mem_union_right _ i.2.1) subset_union_left), (grp_in hw).2⟩
    exact ⟨⟨w, hv⟩, Subtype.ext (grp_unique (hB.hIA _) (hB.hown ⟨w, hv⟩) hw)⟩
  have K := H N hN (hB.data hS) Q α (BatchOK.bad t c A Ib) hα hα1 hQ hVc hsurj (hB.card_bad hc)
    (by convert heqp)
  obtain ⟨M, hM1, hM2, hM3, hM4, hM5⟩ := K (cost (dd c s CG) A t) (24 * (#CG : ℝ) ^ 2 / N)
    (by positivity) cost_empty cost_nonneg (fun M p => by convert cost_mono M p)
    (fun M hM => by convert hrate M hM)
  have G : Matched hB hS Q M := ⟨hM1, hM2, hM3⟩
  refine ⟨newA A M, newt t M, subset_union_left, G.sub, G.state hfree, fun i hi => G.oldt hi, G.loc,
    ?_, by linarith [G.coll_le]⟩
  have h2 : (#(Ib.filter fun i => i ∉ newA A M ∧ (grp c A i).Nonempty) : ℝ) + #M ≤
    Fintype.card {i // Act c A Ib i} := by exact_mod_cast G.missed
  linarith

end CubeTiling
