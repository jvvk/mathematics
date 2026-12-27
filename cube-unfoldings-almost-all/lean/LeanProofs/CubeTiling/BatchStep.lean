import LeanProofs.CubeTiling.Cost

/-!
# Assigning most variables of a batch
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {ι W : Type} [Fintype ι] [Fintype W]

/-- The form of a comparison. -/
def frm (c : W → ι → ℤ) (s : W × W → ℤ) (p : W × W) : ι → ℤ := fun j => c p.2 j - s p * c p.1 j

/-- The differences of two comparisons. -/
def dd (c : W → ι → ℤ) (s : W × W → ℤ) (CG : Finset (W × W)) (q : CG × CG) : ι → ℤ :=
  frm c s q.1 - frm c s q.2

/-- The combinatorial conditions on a batch `Ib` when the variables in `A` have been assigned. -/
structure BatchOK (c : W → ι → ℤ) (s : W × W → ℤ) (CG : Finset (W × W)) (A Ib : Finset ι)
    (K0 K1 : ℕ) : Prop where
  disj : ∀ i ∈ Ib, i ∉ A
  one : ∀ w, In (A ∪ Ib) (c w) → ¬ In A (c w) → ∃ i ∈ Ib, w ∈ grp c A i
  sign : ∀ i ∈ Ib, ∀ w ∈ grp c A i, c w i = 1 ∨ c w i = -1
  size : ∀ i ∈ Ib, #(grp c A i) ≤ K0
  cog : ∀ i ∈ Ib, ∀ v ∈ grp c A i, ∀ u ∈ grp c A i, v ≠ u → (v, u) ∈ CG ∧ s (v, u) = c u i * c v i
  pair : ∀ w w', ¬ In (A ∪ Ib) (c w) → ¬ In (A ∪ Ib) (c w') → In (A ∪ Ib) (c w - c w') →
    ¬ In A (c w - c w') → ∃ i ∈ Ib, In (insert i A) (c w - c w')
  pairs : ∀ i ∈ Ib, #(univ.filter fun q : W × W => ¬ In (A ∪ Ib) (c q.1) ∧ ¬ In (A ∪ Ib) (c q.2) ∧
    In (insert i A) (c q.1 - c q.2) ∧ c q.1 i ≠ c q.2 i) ≤ K1

theorem In.insert_ne {A : Finset ι} {i j : ι} {f : ι → ℤ} (h : In (insert i A) f) (hj : j ∉ A)
    (hij : j ≠ i) : f j = 0 := h j (by simp [hij, hj])

theorem val_insert {N : ℕ} [NeZero N] {A : Finset ι} {i : ι} {f : ι → ℤ} (h : In (insert i A) f)
    (hi : i ∉ A) {t t' : ι → ZMod N} (hA : ∀ j ∈ A, t' j = t j) (h0 : t i = 0) :
    val t' f = (f i : ZMod N) * t' i + val t f := by
  rw [← val_update h0]
  refine val_congr fun j hj => ?_
  by_cases hji : j = i
  · subst hji; rw [Function.update_self]
  · rw [Function.update_of_ne hji]
    exact hA j (by_contra fun hjA => hj (h.insert_ne hjA hji))

theorem Batch.of_mem_eqPairs {N K0 : ℕ} [NeZero N] {I V : Type} [Fintype I] [Fintype V]
    (D : Batch N I V K0) {q : (V × V) × (V × V)} (hq : q ∈ D.eqPairs) :
    (D.own q.1.1 = D.own q.1.2 ∧ q.1.1 ≠ q.1.2) ∧ (D.own q.2.1 = D.own q.2.2 ∧ q.2.1 ≠ q.2.2) ∧
      D.cmp q.1.1 q.1.2 = D.cmp q.2.1 q.2.2 := (mem_filter.1 hq).2

/-- The active variables of a batch: those that place cells. -/
def Act (c : W → ι → ℤ) (A Ib : Finset ι) (i : ι) : Prop := i ∈ Ib ∧ (grp c A i).Nonempty

/-- The cells placed by the batch. -/
abbrev Vb (c : W → ι → ℤ) (A Ib : Finset ι) := {w // In (A ∪ Ib) (c w) ∧ ¬ In A (c w)}

section Group

variable {c : W → ι → ℤ} {A : Finset ι}

theorem grp_in {i : ι} {w : W} (hw : w ∈ grp c A i) : In (insert i A) (c w) ∧ ¬ In A (c w) :=
  ⟨mem_placed.1 (mem_sdiff.1 hw).1, fun h => (mem_sdiff.1 hw).2 (mem_placed.2 h)⟩

theorem grp_ne {i : ι} {w : W} (hw : w ∈ grp c A i) : c w i ≠ 0 := fun h0 =>
  (grp_in hw).2 (insert_in (grp_in hw).1 h0)

theorem grp_unique {i j : ι} {w : W} (hi : i ∉ A) (h1 : w ∈ grp c A i) (h2 : w ∈ grp c A j) :
    i = j := by
  by_contra hne
  exact grp_ne h1 ((grp_in h2).1.insert_ne hi hne)

end Group

variable {N : ℕ} [NeZero N] {c : W → ι → ℤ} {s : W × W → ℤ} {CG : Finset (W × W)} {A Ib : Finset ι}
  {K0 K1 : ℕ} {t : ι → ZMod N}

theorem BatchOK.exists_own (hB : BatchOK c s CG A Ib K0 K1) (v : Vb c A Ib) :
    ∃ i : {i // Act c A Ib i}, v.1 ∈ grp c A i.1 := by
  obtain ⟨i, hi, h⟩ := hB.one v.1 v.2.1 v.2.2
  exact ⟨⟨i, hi, ⟨_, h⟩⟩, h⟩

/-- The variable that places a cell. -/
def BatchOK.own (hB : BatchOK c s CG A Ib K0 K1) (v : Vb c A Ib) : {i // Act c A Ib i} :=
  (hB.exists_own v).choose

variable (hB : BatchOK c s CG A Ib K0 K1)

namespace BatchOK

theorem hown (v : Vb c A Ib) : v.1 ∈ grp c A (hB.own v).1 := (hB.exists_own v).choose_spec

include hB in
theorem hIA (i : {i // Act c A Ib i}) : i.1 ∉ A := hB.disj _ i.2.1

theorem hsg (v : Vb c A Ib) : c v.1 (hB.own v).1 = 1 ∨ c v.1 (hB.own v).1 = -1 :=
  hB.sign _ (hB.own v).2.1 _ (hB.hown v)

theorem own_grp {v u : Vb c A Ib} (h : hB.own v = hB.own u) : u.1 ∈ grp c A (hB.own v).1 := by
  rw [h]; exact hB.hown u

/-- The expression of a cell. -/
def ex (t : ι → ZMod N) (v : Vb c A Ib) : Fin 13 × ZMod N :=
  (if c v.1 (hB.own v).1 = 1 then 7 else 5, val t (c v.1))

theorem ex_slope (v : Vb c A Ib) : slope (hB.ex t v).1 = c v.1 (hB.own v).1 := by
  rcases hB.hsg v with h | h <;> simp only [ex, h] <;> decide

theorem ex_inj (hS : St c A t) (v u : Vb c A Ib) (h1 : hB.own v = hB.own u)
    (h2 : hB.ex t v = hB.ex t u) : v = u := by
  by_contra hne
  have hne' : v.1 ≠ u.1 := fun h => hne (Subtype.ext h)
  have h3 : c v.1 (hB.own v).1 = c u.1 (hB.own v).1 := by
    have := congrArg (fun a => slope a.1) h2
    simp only [hB.ex_slope] at this; rw [this, h1]
  exact hS.inj _ _ hne' (insert_in ((grp_in (hB.hown v)).1.sub (grp_in (hB.own_grp h1)).1)
    (by simp [h3])) (congrArg Prod.snd h2)

theorem own_size (i : {i // Act c A Ib i}) :
    #(univ.filter fun v : Vb c A Ib => hB.own v = i) ≤ K0 := by
  refine le_trans ?_ (hB.size _ i.2.1)
  refine Finset.card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_)
    fun v _ u _ h => Subtype.ext h
  have := (mem_filter.1 hv).2
  exact this ▸ hB.hown v

/-- The batch as data for Lemma 10.5. -/
def data (hS : St c A t) : Batch N {i // Act c A Ib i} (Vb c A Ib) K0 where
  own := hB.own
  x := hB.ex t
  sign v := by unfold ex; split_ifs <;> simp
  inj := hB.ex_inj hS
  size i := by convert hB.own_size i

variable (hS : St c A t)

theorem val_ev (v : Vb c A Ib) (τ : ι → ZMod N) (hτ : ∀ j ∈ A, τ j = t j) :
    val τ (c v.1) = ev ((hB.data hS).x v) (τ (hB.own v).1) := by
  rw [val_insert (grp_in (hB.hown v)).1 (hB.hIA _) hτ (hS.zero _ (hB.hIA _))]
  change _ = ev (hB.ex t v) _
  unfold ev
  rw [hB.ex_slope]; rfl

theorem hcg {v u : Vb c A Ib} (h1 : hB.own v = hB.own u) (h2 : v ≠ u) : (v.1, u.1) ∈ CG ∧
    s (v.1, u.1) = c u.1 (hB.own v).1 * c v.1 (hB.own v).1 :=
  hB.cog _ (hB.own v).2.1 _ (hB.hown v) _ (hB.own_grp h1) fun h => h2 (Subtype.ext h)

theorem hfrm {v u : Vb c A Ib} (h1 : hB.own v = hB.own u) (h2 : v ≠ u) :
    In A (frm c s (v.1, u.1)) ∧
      val t (frm c s (v.1, u.1)) = ((hB.data hS).cmp v u).2 := by
  have h4 := hB.own_grp h1
  have hs := (hB.hcg h1 h2).2
  constructor
  · intro j hj
    simp only [frm, hs]
    by_cases hji : j = (hB.own v).1
    · subst hji
      rcases hB.hsg v with h | h <;> rw [h] <;> ring
    · rw [(grp_in (hB.hown v)).1.insert_ne hj hji, (grp_in h4).1.insert_ne hj hji]; ring
  · have e : val t (frm c s (v.1, u.1)) =
        val t (c u.1) - (s (v.1, u.1) : ZMod N) * val t (c v.1) := by
      simp only [val, frm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [e, hs]
    have hu := hB.hsg u
    rw [← h1] at hu
    simp only [Batch.cmp, data, ex, ← h1]
    rcases hB.hsg v with a | a <;> rcases hu with b | b <;> rw [a, b] <;> simp

theorem eqPairs_le : #(hB.data hS).eqPairs ≤
    #(univ.filter fun q : CG × CG => dd c s CG q = 0) + #(coll (dd c s CG) A t) := by
  let f : (Vb c A Ib × Vb c A Ib) × (Vb c A Ib × Vb c A Ib) → (W × W) × (W × W) := fun q =>
    ((q.1.1.1, q.1.2.1), (q.2.1.1, q.2.2.1))
  have hf : Function.Injective f := by
    rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ ⟨⟨e, g⟩, ⟨e', g'⟩⟩ hfe
    simp only [f, Prod.mk.injEq] at hfe
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hfe
    rw [Subtype.ext h1, Subtype.ext h2, Subtype.ext h3, Subtype.ext h4]
  let T := (univ.filter fun q : CG × CG => dd c s CG q = 0) ∪ coll (dd c s CG) A t
  have h1 : (hB.data hS).eqPairs.image f ⊆ T.image fun r => (r.1.1, r.2.1) := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, h3⟩ := Batch.of_mem_eqPairs _ hq
    obtain ⟨g1, g2⟩ := hB.hfrm hS a1 a2
    obtain ⟨g3, g4⟩ := hB.hfrm hS b1 b2
    have k1 : (q.1.1.1, q.1.2.1) ∈ CG := (hB.hcg a1 a2).1
    have k2 : (q.2.1.1, q.2.2.1) ∈ CG := (hB.hcg b1 b2).1
    refine mem_image.2 ⟨(⟨_, k1⟩, ⟨_, k2⟩), ?_, rfl⟩
    refine mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, g1.sub g3⟩, ?_⟩)
    change val t (frm c s _ - frm c s _) = 0
    rw [val_sub, g2, g4, h3, sub_self]
  rw [← Finset.card_image_of_injective _ hf]
  exact (Finset.card_le_card h1).trans (Finset.card_image_le.trans (Finset.card_union_le _ _))

/-- The values excluded for the sake of pairs that are not placed. -/
def bad (t : ι → ZMod N) (c : W → ι → ℤ) (A Ib : Finset ι) (i : {i // Act c A Ib i}) :
    Finset (ZMod N) :=
  (univ.filter fun q : W × W => ¬ In (A ∪ Ib) (c q.1) ∧ ¬ In (A ∪ Ib) (c q.2) ∧
    In (insert i.1 A) (c q.1 - c q.2) ∧ c q.1 i.1 ≠ c q.2 i.1).biUnion fun q =>
      univ.filter fun z : ZMod N =>
        ((c q.1 i.1 - c q.2 i.1 : ℤ) : ZMod N) * z = val t (c q.2) - val t (c q.1)

include hB in
theorem card_bad (hc : ∀ w i, |c w i| ≤ 6) (i : {i // Act c A Ib i}) :
    #(bad t c A Ib i) ≤ 12 * K1 := by
  refine (Finset.card_biUnion_le_card_mul _ _ 12 fun q hq => ?_).trans
    (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (hB.pairs _ i.2.1))
  refine (card_int_mul_eq (sub_ne_zero.2 (mem_filter.1 hq).2.2.2.2) _).trans ?_
  have := abs_le.1 (hc q.1 i.1); have := abs_le.1 (hc q.2 i.1); omega

end BatchOK
end CubeTiling
