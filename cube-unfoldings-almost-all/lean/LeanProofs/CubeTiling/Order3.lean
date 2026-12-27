import LeanProofs.CubeTiling.Order2
import LeanProofs.CubeTiling.BatchStep

/-!
# Copied variables and batches (Section 11.2)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset
open scoped Classical

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]

/-- A relation of bounded degree has a proper colouring. -/
theorem exists_col (r : I → I → Prop) (hr : ∀ i j, r i j → r j i) (D : ℕ)
    (hD : ∀ i, #(univ.filter fun j => r i j) ≤ D) (A : Finset I) :
    ∃ col : I → ℕ, (∀ i, col i < D + 1) ∧ ∀ i ∈ A, ∀ j ∈ A, r i j → col i = col j → i = j := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => Nat.succ_pos _, by simp⟩
  | insert a A ha ih =>
    obtain ⟨col, h1, h2⟩ := ih
    obtain ⟨n, hn, hn'⟩ : ∃ n ∈ range (D + 1), n ∉ (univ.filter fun j => r a j).image col := by
      by_contra hcon
      push Not at hcon
      have := (Finset.card_le_card hcon).trans (Finset.card_image_le.trans (hD a))
      rw [Finset.card_range] at this; omega
    have key : ∀ j ∈ A, r a j → n ≠ col j := fun j _ hj h =>
      hn' (mem_image.2 ⟨j, by simp [hj], h.symm⟩)
    have hne : ∀ j ∈ A, j ≠ a := fun j hj h => ha (h ▸ hj)
    refine ⟨Function.update col a n, fun i => ?_, fun i hi j hj hij h => ?_⟩
    · by_cases h : i = a
      · subst h; rw [Function.update_self]; exact Finset.mem_range.1 hn
      · rw [Function.update_of_ne h]; exact h1 i
    · rcases Finset.mem_insert.1 hi with hi' | hi' <;> rcases Finset.mem_insert.1 hj with hj' | hj'
      · rw [hi', hj']
      · subst hi'
        rw [Function.update_self, Function.update_of_ne (hne j hj')] at h
        exact absurd h (key j hj' hij)
      · subst hj'
        rw [Function.update_self, Function.update_of_ne (hne i hi')] at h
        exact absurd h.symm (key i hi' (hr _ _ hij))
      · rw [Function.update_of_ne (hne i hi'), Function.update_of_ne (hne j hj')] at h
        exact h2 i hi' j hj' hij h

/-- The signs of the coefficients of variables without copies. -/
structure Signs (p : V → Option V) (opp : V → V) (ax : V → I) (e : W → V) (c : W → I → ℤ)
    (sg : V → ℤ) : Prop where
  one : ∀ z, sg z = 1 ∨ sg z = -1
  coef : ∀ z w, Le p z (e w) → (∀ z', ax z' = ax z → ¬ Le p (opp z') z') → c w (ax z) = sg z
  opp : ∀ z, ax (opp z) = ax z → ¬ Le p (opp z) z → ¬ Le p (opp (opp z)) (opp z) →
    sg (opp z) = - sg z

/-- What is known about a comparison. -/
def Compar (p : V → Option V) (opp : V → V) (S : Finset V) (ax : V → I) (e : W → V) (s : W × W → ℤ)
    (q : W × W) : Prop :=
  q.1 ≠ q.2 ∧ ∃ z z', z ∉ S ∧ z' ∉ S ∧ Le p z (e q.1) ∧ Le p z' (e q.2) ∧ ax z = ax z' ∧
    ((s q = 1 ∧ z = z') ∨ (s q = -1 ∧ z' = opp z))

namespace Axes
variable {p : V → Option V} {o : V} {opp : V → V} {ax : V → I} {e : W → V} {c : W → I → ℤ}
  (X : Axes p o opp ax e c) {S : Finset V} {K : ℕ}
include X

/-- The bounds when the variables of the skeleton have been assigned. -/
theorem after (hK : ∀ v, v ∉ S → #(desc p v) ≤ K) {A : Finset I} (hA : S.image ax ⊆ A) {i : I}
    (hi : i ∉ A) : #(grp c A i) ≤ 6 * K ∧ #(prs c A i) ≤ 48 * K ^ 2 := by
  have h1 : ∀ t, ax t ∉ A → t ∉ S := fun t h h' => h (hA (mem_image_of_mem _ h'))
  have h2 : ∀ t, (ax t = i ∨ ax t ∉ insert i A) → #(desc p t) ≤ K := by
    rintro t (rfl | h)
    · exact hK t (h1 t hi)
    · exact hK t (h1 t fun h' => h (Finset.mem_insert_of_mem h'))
  exact ⟨X.grp_le' (desc p) (fun t w _ hb => mem_filter.2 ⟨mem_univ _, hb.1⟩) fun t h => h2 t (Or.inl h),
    X.prs_le (desc p) (fun t w _ hb => mem_filter.2 ⟨mem_univ _, hb.1⟩) h2⟩

/-- **The copied variables and the batches.** -/
theorem batches {sg : V → ℤ} (Z : Signs p opp ax e c sg) (hup : ∀ u v, Le p u v → v ∈ S → u ∈ S)
    (hK : ∀ v, v ∉ S → #(desc p v) ≤ K) {nc : ℕ}
    (hnc : #(univ.filter fun v => v ∉ S ∧ Le p (opp v) v ∧ ax v ∉ S.image ax) ≤ nc) :
    ∃ (Cp : List I) (b : ℕ → Finset I) (CG : Finset (W × W)) (s : W × W → ℤ),
      let Q : ℕ → Finset I := fun j => S.image ax ∪ Cp.toFinset ∪ (range j).biUnion b
      Cp.Nodup ∧ Disjoint (S.image ax) Cp.toFinset ∧
      (∀ l1 i l2, Cp = l1 ++ i :: l2 → #(grp c (S.image ax ∪ l1.toFinset) i) ≤ 6 * K ∧
        #(prs c (S.image ax ∪ l1.toFinset) i) ≤ 48 * K ^ 2) ∧
      #(placed c (S.image ax ∪ Cp.toFinset)) ≤ #(placed c (S.image ax)) + 6 * K * nc ∧
      (∀ j < 6 * K + 1, BatchOK c s CG (Q j) (b j) (6 * K) (48 * K ^ 2)) ∧
      (∀ j < 6 * K + 1, ∀ A', Q j ⊆ A' → ∀ i ∉ A', #(grp c A' i) ≤ 6 * K ∧ #(prs c A' i) ≤ 48 * K ^ 2) ∧
      Q (6 * K + 1) = univ ∧ (∀ q, |s q| ≤ 1) ∧ #CG ≤ 6 * K * Fintype.card W ∧
      ∀ q ∈ CG, Compar p opp S ax e s q := by
  let Cs : Finset I := (univ.filter fun v => v ∉ S ∧ Le p (opp v) v).image ax \ S.image ax
  have hCs : #Cs ≤ nc := by
    refine (Finset.card_le_card fun i hi => ?_).trans ((Finset.card_image_le (f := ax)).trans hnc)
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
    obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hv
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h3, h4, h2⟩)
  let r : I → I → Prop := fun i j => ∃ t u u', t ∉ S ∧ Le p t u ∧ Le p t u' ∧ ax u = i ∧ ax u' = j
  have hr : ∀ i j, r i j → r j i := fun i j ⟨t, u, u', h1, h2, h3, h4, h5⟩ =>
    ⟨t, u', u, h1, h3, h2, h5, h4⟩
  have htop : ∀ u, ∃ F : Finset V, #F ≤ K ∧ ∀ t, t ∉ S → Le p t u → desc p t ⊆ F := by
    intro u
    by_cases h : ∃ t, t ∉ S ∧ Le p t u
    · obtain ⟨t1, h1⟩ := h
      obtain ⟨t0, ht0, hmin⟩ := (univ.filter fun t => t ∉ S ∧ Le p t u).exists_min_image (dep p)
        ⟨t1, by simpa using h1⟩
      simp only [mem_filter, mem_univ, true_and] at ht0 hmin
      refine ⟨desc p t0, hK t0 ht0.1, fun t g1 g2 => ?_⟩
      have h2 : Le p t0 t := by
        rcases ht0.2.total g2 with h | h
        · exact h
        · by_cases e : t = t0
          · rw [e]; exact Le.refl _
          · exact absurd (dep_lt X.tree h e) (not_lt.2 (hmin t ⟨g1, g2⟩))
      intro w hw
      simp only [desc, mem_filter, mem_univ, true_and] at hw ⊢
      exact h2.trans hw
    · push Not at h
      exact ⟨∅, by simp, fun t g1 g2 => absurd g2 (h t g1)⟩
  choose F hF1 hF2 using htop
  have hdeg : ∀ i, #(univ.filter fun j => r i j) ≤ 6 * K := by
    intro i
    have : (univ.filter fun j => r i j) ⊆ (univ.filter fun u => ax u = i).biUnion fun u =>
        (F u).image ax := by
      intro j hj
      obtain ⟨t, u, u', h1, h2, h3, h4, h5⟩ := (mem_filter.1 hj).2
      exact mem_biUnion.2 ⟨u, by simp [h4], mem_image.2 ⟨u', hF2 u t h1 h2 (by simp [desc, h3]), h5⟩⟩
    exact (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ K fun u _ =>
      Finset.card_image_le.trans (hF1 u)).trans (Nat.mul_le_mul_right _ (X.heads i)))
  obtain ⟨col, hcol, hcol'⟩ := exists_col r hr (6 * K) (fun i => by convert hdeg i) univ
  let b : ℕ → Finset I := fun j => univ.filter fun i => i ∉ S.image ax ∧ i ∉ Cs ∧ col i = j
  let Q : ℕ → Finset I := fun j => S.image ax ∪ Cs.toList.toFinset ∪ (range j).biUnion b
  have hQ : ∀ j i, i ∈ Q j ↔ i ∈ S.image ax ∨ i ∈ Cs ∨ col i < j := by
    intro j i
    simp only [Q, b, mem_union, Finset.toList_toFinset, mem_biUnion, Finset.mem_range, mem_filter,
      mem_univ, true_and]
    constructor
    · rintro ((h | h) | ⟨k, hk, -, -, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (h ▸ hk))
    · intro h
      by_cases h1 : i ∈ S.image ax
      · exact Or.inl (Or.inl h1)
      by_cases h2 : i ∈ Cs
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨col i, (h.resolve_left h1).resolve_left h2, h1, h2, rfl⟩
  have hSQ : ∀ j, S.image ax ⊆ Q j := fun j i hi => (hQ j i).2 (Or.inl hi)
  have hbS : ∀ j z, ax z ∈ b j → z ∉ S := fun j z h hz =>
    (mem_filter.1 h).2.1 (mem_image_of_mem _ hz)
  have hbs : ∀ j i, i ∈ b j → ∀ z, ax z = i → ¬ Le p (opp z) z := by
    rintro j i h z rfl hc
    refine (mem_filter.1 h).2.2.1 (mem_sdiff.2 ⟨mem_image.2 ⟨z, by simp [hbS j z h, hc], rfl⟩, ?_⟩)
    exact (mem_filter.1 h).2.1
  have hdisj : ∀ j, ∀ i ∈ b j, i ∉ Q j := by
    intro j i hi h
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hi
    rcases (hQ j i).1 h with h | h | h
    · exact h1 h
    · exact h2 h
    · omega
  -- two variables of a batch in one component are equal
  have hsame : ∀ j t u u', t ∉ S → Le p t u → Le p t u' → ax u ∈ b j → ax u' ∈ b j → ax u = ax u' :=
    fun j t u u' h1 h2 h3 h4 h5 => hcol' _ (mem_univ _) _ (mem_univ _) ⟨t, u, u', h1, h2, h3, rfl, rfl⟩
      ((mem_filter.1 h4).2.2.2.trans (mem_filter.1 h5).2.2.2.symm)
  let T : W × W → I → Prop := fun q i => ∃ j < 6 * K + 1, i ∈ b j ∧ q.1 ∈ grp c (Q j) i ∧
    q.2 ∈ grp c (Q j) i
  have hQsucc : ∀ j i, i ∈ b j → insert i (Q j) ⊆ Q (j + 1) := by
    intro j i hi k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact (hQ _ _).2 (Or.inr (Or.inr (by have := (mem_filter.1 hi).2.2.2; omega)))
    · rcases (hQ _ _).1 hk with h | h | h
      · exact (hQ _ _).2 (Or.inl h)
      · exact (hQ _ _).2 (Or.inr (Or.inl h))
      · exact (hQ _ _).2 (Or.inr (Or.inr (by omega)))
  have hQmono : ∀ j k, j ≤ k → Q j ⊆ Q k := fun j k hjk i hi => by
    rcases (hQ _ _).1 hi with h | h | h
    · exact (hQ _ _).2 (Or.inl h)
    · exact (hQ _ _).2 (Or.inr (Or.inl h))
    · exact (hQ _ _).2 (Or.inr (Or.inr (by omega)))
  have huni : ∀ w j j' i i', i ∈ b j → i' ∈ b j' → w ∈ grp c (Q j) i → w ∈ grp c (Q j') i' →
      j = j' ∧ i = i' := by
    have aux : ∀ w j j' i i', i ∈ b j → w ∈ grp c (Q j) i → w ∈ grp c (Q j') i' → ¬ j < j' := by
      intro w j j' i i' h1 h3 h4 hlt
      exact (grp_in h4).2 (((grp_in h3).1.mono (hQsucc j i h1)).mono (hQmono _ _ hlt))
    intro w j j' i i' h1 h2 h3 h4
    have e : j = j' := le_antisymm (not_lt.1 (aux w j' j i' i h2 h4 h3)) (not_lt.1 (aux w j j' i i' h1 h3 h4))
    subst e
    exact ⟨rfl, grp_unique (hdisj j i h1) h3 h4⟩
  let CG : Finset (W × W) := univ.filter fun q => q.1 ≠ q.2 ∧ ∃ i, T q i
  let s : W × W → ℤ := fun q => if h : ∃ i, T q i then c q.2 h.choose * c q.1 h.choose else 0
  have hs : ∀ q i, T q i → s q = c q.2 i * c q.1 i := by
    intro q i hi
    have h : ∃ i, T q i := ⟨i, hi⟩
    have e : h.choose = i := by
      obtain ⟨j, -, g1, g2, -⟩ := h.choose_spec
      obtain ⟨j', -, g1', g2', -⟩ := hi
      exact (huni _ _ _ _ _ g1 g1' g2 g2').2
    simp only [s]; rw [dif_pos h, e]
  have hsign : ∀ j i w, i ∈ b j → w ∈ grp c (Q j) i → ∃ z, ax z = i ∧ Le p z (e w) ∧ c w i = sg z := by
    intro j i w hi hw
    obtain ⟨z, hz, hb⟩ := X.mem_grp hw
    subst hz
    exact ⟨z, rfl, hb.1, Z.coef z w hb.1 (hbs j _ hi)⟩
  have hpm : ∀ j i w, i ∈ b j → w ∈ grp c (Q j) i → c w i = 1 ∨ c w i = -1 := fun j i w hi hw => by
    obtain ⟨z, -, -, h⟩ := hsign j i w hi hw; rw [h]; exact Z.one z
  refine ⟨Cs.toList, b, CG, s, Cs.nodup_toList, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.toList_toFinset]; exact Finset.disjoint_sdiff
  · intro l1 i l2 h
    refine X.after hK subset_union_left ?_
    have hnd := Cs.nodup_toList
    have hi : i ∈ Cs := by rw [← Finset.mem_toList, h]; simp
    rw [h] at hnd
    simp only [mem_union, List.mem_toFinset, not_or]
    exact ⟨(mem_sdiff.1 hi).2, fun h' => (List.nodup_append.1 hnd).2.2 i h' i (by simp) rfl⟩
  · rw [Finset.toList_toFinset]
    have h1 : (placed c (S.image ax ∪ Cs)).image e ⊆ (placed c (S.image ax)).image e ∪
        Cs.biUnion fun i => (univ.filter fun u => ax u = i).biUnion (desc p) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      by_cases h : In (S.image ax) (c w)
      · exact mem_union_left _ (mem_image_of_mem _ (mem_placed.2 h))
      · rw [X.mem] at h
        push Not at h
        obtain ⟨z, hz, h⟩ := h
        have h2 := ((mem_union.1 ((X.mem _ _).1 (mem_placed.1 hw) z hz)).resolve_left h)
        exact mem_union_right _ (mem_biUnion.2 ⟨_, h2, mem_biUnion.2 ⟨z, by simp, by simp [desc, hz]⟩⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ X.inj, Finset.card_image_of_injective _ X.inj] at h2
    have h3 : #(Cs.biUnion fun i => (univ.filter fun u => ax u = i).biUnion (desc p)) ≤ #Cs * (6 * K) := by
      refine Finset.card_biUnion_le_card_mul _ _ _ fun i hi => ?_
      refine (Finset.card_biUnion_le_card_mul _ _ K fun u hu => hK u fun h => ?_).trans
        (Nat.mul_le_mul_right _ (X.heads i))
      exact (mem_sdiff.1 hi).2 (mem_image.2 ⟨u, h, (mem_filter.1 hu).2⟩)
    have h4 := Nat.mul_le_mul_right (6 * K) hCs
    rw [Nat.mul_comm (6 * K) nc]; omega
  · intro j hj
    change BatchOK c s CG (Q j) (b j) (6 * K) (48 * K ^ 2)
    refine ⟨hdisj j, ?_, fun i hi w hw => hpm j i w hi hw, fun i hi => (X.after hK (hSQ j) (hdisj j i hi)).1,
      ?_, ?_, ?_⟩
    · intro w h1 h2
      have h1' := (X.mem _ _).1 h1
      rw [X.mem] at h2
      push Not at h2
      obtain ⟨z, hz, h3⟩ := h2
      have hzb : ax z ∈ b j := (mem_union.1 (h1' z hz)).resolve_left h3
      refine ⟨ax z, hzb, mem_sdiff.2 ⟨mem_placed.2 ((X.mem _ _).2 fun z' hz' => ?_), fun h =>
        h3 ((X.mem _ _).1 (mem_placed.1 h) z hz)⟩⟩
      rcases mem_union.1 (h1' z' hz') with h | h
      · exact Finset.mem_insert_of_mem h
      · refine Finset.mem_insert.2 (Or.inl ?_)
        rcases hz.total hz' with g | g
        · exact (hsame j z z z' (hbS j z hzb) (Le.refl _) g hzb h).symm
        · exact (hsame j z' z z' (hbS j z' h) g (Le.refl _) hzb h).symm
    · intro i hi v hv u hu hne
      have hT : T (v, u) i := ⟨j, hj, hi, hv, hu⟩
      exact ⟨mem_filter.2 ⟨mem_univ _, hne, i, hT⟩, hs _ i hT⟩
    · intro w w' h1 h2 h3 h4
      rw [X.mem] at h1
      push Not at h1
      obtain ⟨t, ht, ht'⟩ := h1
      rw [X.sub] at h3 h4
      obtain ⟨z, h4⟩ := not_forall.1 h4
      obtain ⟨hz, hz'⟩ := Classical.not_imp.1 h4
      have hzb : ax z ∈ b j := (mem_union.1 (h3 z hz)).resolve_left hz'
      have htsep : Le p t (e w) ↔ Le p t (e w') := by_contra fun h => ht' (h3 t h)
      have htS : t ∉ S := fun h => ht' (mem_union_left _ (hSQ j (mem_image_of_mem _ h)))
      have hbelow : ∀ y, ¬ (Le p y (e w) ↔ Le p y (e w')) → Le p t y := by
        intro y hy
        have hyt : ¬ Le p y t := fun h => hy ⟨fun _ => h.trans (htsep.1 ht), fun _ => h.trans ht⟩
        by_cases g : Le p y (e w)
        · exact (ht.total g).resolve_right hyt
        · have g' : Le p y (e w') := by_contra fun g' => hy ⟨fun h => absurd h g, fun h => absurd h g'⟩
          exact ((htsep.1 ht).total g').resolve_right hyt
      refine ⟨ax z, hzb, (X.sub _ _ _).2 fun y hy => ?_⟩
      rcases mem_union.1 (h3 y hy) with h | h
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert.2 (Or.inl (hsame j t z y htS (hbelow z hz) (hbelow y hy) hzb h).symm)
    · intro i hi
      refine (Finset.card_le_card fun q hq => ?_).trans (X.after hK (hSQ j) (hdisj j i hi)).2
      obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨mem_univ _, h3, h4, fun h => h1 (h.mono subset_union_left),
        fun h => h2 (h.mono subset_union_left)⟩
  · intro j _ A' hA' i hi
    exact X.after hK ((hSQ j).trans hA') hi
  · refine Finset.eq_univ_of_forall fun i => (hQ _ i).2 (Or.inr (Or.inr (hcol i)))
  · intro q
    by_cases h : ∃ i, T q i
    · obtain ⟨i, hi⟩ := h
      rw [hs q i hi]
      obtain ⟨j, -, g1, g2, g3⟩ := hi
      rcases hpm j i _ g1 g2 with a | a <;> rcases hpm j i _ g1 g3 with b | b <;> rw [a, b] <;> simp
    · simp only [s]; rw [dif_neg h]; simp
  · have h1 : CG ⊆ (univ : Finset W).biUnion fun v => (univ.filter fun u => ∃ i, T (v, u) i).image
        fun u => (v, u) := by
      rintro ⟨v, u⟩ h
      exact mem_biUnion.2 ⟨v, mem_univ _, mem_image.2 ⟨u, by simpa using (mem_filter.1 h).2.2, rfl⟩⟩
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ (6 * K) fun v _ => ?_).trans
      (by rw [Finset.card_univ, Nat.mul_comm]))
    refine Finset.card_image_le.trans ?_
    by_cases h : ∃ j i, i ∈ b j ∧ v ∈ grp c (Q j) i
    · obtain ⟨j, i, h2, h3⟩ := h
      refine (Finset.card_le_card fun u hu => ?_).trans (X.after hK (hSQ j) (hdisj j i h2)).1
      obtain ⟨i', j', -, g1, g2, g3⟩ := (mem_filter.1 hu).2
      obtain ⟨rfl, rfl⟩ := huni v _ _ _ _ g1 h2 g2 h3
      exact g3
    · rw [Finset.filter_eq_empty_iff.2 fun u _ ⟨i, j, _, g1, g2, _⟩ => h ⟨j, i, g1, g2⟩]; simp
  · intro q hq
    obtain ⟨-, hne, i, hT⟩ := mem_filter.1 hq
    have hsq := hs q i hT
    obtain ⟨j, -, g1, g2, g3⟩ := hT
    obtain ⟨z, a1, a2, a3⟩ := hsign j i _ g1 g2
    obtain ⟨z', b1, b2, b3⟩ := hsign j i _ g1 g3
    rw [a3, b3] at hsq
    refine ⟨hne, z, z', hbS j z (a1 ▸ g1), hbS j z' (b1 ▸ g1), a2, b2, a1.trans b1.symm, ?_⟩
    rcases X.seeds z z' (a1.trans b1.symm) (hbs j i g1 z a1) (hbs j i g1 z' b1) with h | h
    · subst h
      left; refine ⟨?_, rfl⟩
      rw [hsq]; rcases Z.one z with h | h <;> rw [h] <;> norm_num
    · right
      have h1 := Z.opp z' (by rw [← h, a1, b1]) (hbs j i g1 z' b1) (by rw [← h]; exact hbs j i g1 z a1)
      by_cases hinv : opp z = z'
      · refine ⟨?_, hinv.symm⟩
        rw [hsq, h, h1]; rcases Z.one z' with h | h <;> rw [h] <;> norm_num
      · rcases X.seeds z' z (b1.trans a1.symm) (hbs j i g1 z' b1) (hbs j i g1 z a1) with h' | h'
        · subst h'
          rw [← h] at h1
          rcases Z.one z' with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
        · exact absurd h'.symm hinv

end Axes
end CubeTiling
