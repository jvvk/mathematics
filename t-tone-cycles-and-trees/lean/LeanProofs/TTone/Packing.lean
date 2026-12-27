import Mathlib

/-!
# Moving a maximum triple packing off itself

`B` is a set of three colours and `P` a maximum packing of triples of the other colours. For a
triple `A ∈ P` there is a permutation of the colours which exchanges `A` and `B` and maps no triple
of `P` to a triple of `P` (`exists_perm_disjoint`).
-/

open Finset Equiv

namespace TTone

variable {C : Type*} [DecidableEq C]

/-- Triples which avoid `B` and pairwise share at most one colour. -/
def IsPacking (B : Finset C) (P : Finset (Finset C)) : Prop :=
  (∀ T ∈ P, T.card = 3 ∧ Disjoint T B) ∧ ∀ T ∈ P, ∀ T' ∈ P, T ≠ T' → (T ∩ T').card ≤ 1

/-- A colour set `B` together with a maximum packing on the other colours. -/
structure Frame (B : Finset C) (P : Finset (Finset C)) : Prop where
  card : B.card = 3
  packing : IsPacking B P
  max : ∀ Q, IsPacking B Q → Q.card ≤ P.card

variable {A B : Finset C} {P : Finset (Finset C)}

/-- Two triples of a packing with two common points are equal. -/
lemma IsPacking.eq_of_two (h : IsPacking B P) {T T' : Finset C} (hT : T ∈ P) (hT' : T' ∈ P)
    {a b : C} (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) (ha' : a ∈ T') (hb' : b ∈ T') : T = T' := by
  by_contra hne
  have h1 := h.2 T hT T' hT' hne
  have h2 : ({a, b} : Finset C) ⊆ T ∩ T' := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact mem_inter.2 ⟨ha, ha'⟩
    · rw [mem_singleton.1 hc]; exact mem_inter.2 ⟨hb, hb'⟩
  have := card_le_card h2
  rw [card_pair hab] at this
  omega

/-- A packing is carried along by a permutation of the colours. -/
lemma IsPacking.map (h : IsPacking B P) (σ : Perm C) :
    IsPacking (B.map σ.toEmbedding) (P.map (mapEmbedding σ.toEmbedding).toEmbedding) := by
  constructor
  · intro T₀ hT₀
    obtain ⟨T, hT, rfl⟩ := mem_map.1 hT₀
    exact ⟨(card_map _).trans (h.1 T hT).1, (disjoint_map _).2 (h.1 T hT).2⟩
  · intro T₀ hT₀ T₁ hT₁ hne
    obtain ⟨T, hT, rfl⟩ := mem_map.1 hT₀
    obtain ⟨T', hT', rfl⟩ := mem_map.1 hT₁
    have h1 := h.2 T hT T' hT' fun e ↦ hne (by rw [e])
    change (T.map σ.toEmbedding ∩ T'.map σ.toEmbedding).card ≤ 1
    rwa [← map_inter, card_map]

omit [DecidableEq C] in
lemma map_map_symm (σ : Perm C) (T : Finset C) :
    (T.map σ.symm.toEmbedding).map σ.toEmbedding = T := by
  ext c; simp [mem_map_equiv]

lemma Frame.map (h : Frame B P) (σ : Perm C) :
    Frame (B.map σ.toEmbedding) (P.map (mapEmbedding σ.toEmbedding).toEmbedding) where
  card := (card_map _).trans h.card
  packing := h.packing.map σ
  max Q hQ := by
    have h1 := hQ.map σ.symm
    rw [show (B.map σ.toEmbedding).map σ.symm.toEmbedding = B from map_map_symm σ.symm B] at h1
    have h2 := h.max _ h1
    rw [card_map] at h2 ⊢; exact h2

/-- `x` lies in a triple which meets `A`. -/
def Touches (P : Finset (Finset C)) (A : Finset C) (x : C) : Prop :=
  ∃ T ∈ P, x ∈ T ∧ ¬ Disjoint T A

/-- At most one colour outside `A` and `B` is in no triple meeting `A`: with two of them the triple
`{a, b, c} = A` could be replaced by `{a, b, x}` and `{a, c, y}`. -/
lemma Frame.touches (h : Frame B P) (hA : A ∈ P) {x y : C} (hxy : x ≠ y) (hxA : x ∉ A)
    (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B) : Touches P A x ∨ Touches P A y := by
  by_contra hcon
  obtain ⟨hx, hy⟩ := not_or.1 hcon
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (h.packing.1 A hA).1
  have hdis := (h.packing.1 _ hA).2
  simp only [mem_insert, mem_singleton, not_or] at hxA hyA
  simp only [disjoint_insert_left, disjoint_singleton_left] at hdis
  have hx' : ∀ T ∈ P, x ∈ T → a ∉ T ∧ b ∉ T := fun T hT hxT ↦ by
    have := not_not.1 fun hd ↦ hx ⟨T, hT, hxT, hd⟩
    simp only [disjoint_insert_right, disjoint_singleton_right] at this
    exact ⟨this.1, this.2.1⟩
  have hy' : ∀ T ∈ P, y ∈ T → a ∉ T ∧ c ∉ T := fun T hT hyT ↦ by
    have := not_not.1 fun hd ↦ hy ⟨T, hT, hyT, hd⟩
    simp only [disjoint_insert_right, disjoint_singleton_right] at this
    exact ⟨this.1, this.2.2⟩
  -- a new triple shares at most one colour with every old triple other than `A`
  have share : ∀ p q z : C, p ≠ q → p ∈ ({a, b, c} : Finset C) → q ∈ ({a, b, c} : Finset C) →
      (∀ T ∈ P, z ∈ T → p ∉ T ∧ q ∉ T) → ∀ T ∈ P, T ≠ {a, b, c} →
      (({p, q, z} : Finset C) ∩ T).card ≤ 1 := by
    intro p q z hpq hp hq hz T hT hne
    rw [card_le_one]
    intro s hs s' hs'
    simp only [mem_inter, mem_insert, mem_singleton] at hs hs'
    have h2 : ¬ (p ∈ T ∧ q ∈ T) := fun hh ↦
      hne (h.packing.eq_of_two hT hA hpq hh.1 hh.2 hp hq)
    have h3 := hz T hT
    grind
  have hN1 : ({a, b, x} : Finset C) ∉ P := fun hh ↦ (hx' _ hh (by simp)).1 (by simp)
  have hN2 : ({a, c, y} : Finset C) ∉ P := fun hh ↦ (hy' _ hh (by simp)).1 (by simp)
  have hN3 : ({a, b, x} : Finset C) ≠ {a, c, y} := by
    intro e
    have : b ∈ ({a, c, y} : Finset C) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact hab h.symm
    · exact hbc h
    · exact hyA.2.1 h.symm
  have hN4 : (({a, b, x} : Finset C) ∩ {a, c, y}).card ≤ 1 := by
    rw [card_le_one]
    intro s hs s' hs'
    simp only [mem_inter, mem_insert, mem_singleton] at hs hs'
    have e : ∀ s, (s = a ∨ s = b ∨ s = x) ∧ (s = a ∨ s = c ∨ s = y) → s = a := by
      rintro s ⟨rfl | rfl | rfl, h | h | h⟩
      all_goals first | rfl | exact h | skip
      · exact absurd h hbc
      · exact absurd h.symm hyA.2.1
      · exact absurd h hxA.2.2
      · exact absurd h hxy
    rw [e s hs, e s' hs']
  have hpack : IsPacking B (insert {a, b, x} (insert {a, c, y} (P.erase {a, b, c}))) := by
    have s1 := share a b x hab (by simp) (by simp) hx'
    have s2 := share a c y hac (by simp) (by simp) hy'
    constructor
    · intro T hT
      rcases mem_insert.1 hT with rfl | hT
      · refine ⟨card_eq_three.2 ⟨a, b, x, hab, Ne.symm hxA.1, Ne.symm hxA.2.1, rfl⟩, ?_⟩
        simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hdis.1, hdis.2.1, hxB⟩
      rcases mem_insert.1 hT with rfl | hT
      · refine ⟨card_eq_three.2 ⟨a, c, y, hac, Ne.symm hyA.1, Ne.symm hyA.2.2, rfl⟩, ?_⟩
        simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hdis.1, hdis.2.2, hyB⟩
      · exact h.packing.1 T (mem_of_mem_erase hT)
    · intro T hT T' hT' hne
      rcases mem_insert.1 hT with rfl | hT <;> rcases mem_insert.1 hT' with rfl | hT'
      · exact absurd rfl hne
      · rcases mem_insert.1 hT' with rfl | hT'
        · exact hN4
        · exact s1 T' (mem_of_mem_erase hT') (ne_of_mem_erase hT')
      · rw [inter_comm]
        rcases mem_insert.1 hT with rfl | hT
        · exact hN4
        · exact s1 T (mem_of_mem_erase hT) (ne_of_mem_erase hT)
      · rcases mem_insert.1 hT with rfl | hT <;> rcases mem_insert.1 hT' with rfl | hT'
        · exact absurd rfl hne
        · exact s2 T' (mem_of_mem_erase hT') (ne_of_mem_erase hT')
        · rw [inter_comm]; exact s2 T (mem_of_mem_erase hT) (ne_of_mem_erase hT)
        · exact h.packing.2 T (mem_of_mem_erase hT) T' (mem_of_mem_erase hT') hne
  have h1 := h.max _ hpack
  rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem hA] at h1
  · have := card_pos.2 ⟨_, hA⟩; omega
  · exact fun hh ↦ hN2 (mem_of_mem_erase hh)
  · rw [mem_insert, not_or]
    exact ⟨hN3, fun hh ↦ hN1 (mem_of_mem_erase hh)⟩

variable [Fintype C]

/-- The triples at `x` which avoid `A`. -/
def star (P : Finset (Finset C)) (A : Finset C) (x : C) : Finset (Finset C) :=
  P.filter fun T ↦ x ∈ T ∧ Disjoint T A

/-- The triples at `x` avoiding `A` take their other colours in pairs from outside `A`, `B`; if `x`
touches `A` then one more colour is used up. -/
lemma Frame.star_card (h : Frame B P) (hA : A ∈ P) {x : C} (hxA : x ∉ A) (hxB : x ∉ B) :
    2 * (star P A x).card + 1 ≤ ((A ∪ B)ᶜ).card ∧
      (Touches P A x → 2 * (star P A x).card + 2 ≤ ((A ∪ B)ᶜ).card) := by
  set U := (star P A x).biUnion fun T ↦ T.erase x with hU
  have hcard : U.card = 2 * (star P A x).card := by
    rw [hU, card_biUnion, sum_congr rfl fun T hT ↦ ?_, sum_const, smul_eq_mul, mul_comm]
    · have := mem_filter.1 hT
      rw [card_erase_of_mem this.2.1, (h.packing.1 T this.1).1]
    · intro T hT T' hT' hne
      have h1 := mem_filter.1 hT
      have h2 := mem_filter.1 hT'
      change Disjoint _ _
      rw [disjoint_left]
      intro c hc hc'
      exact hne (h.packing.eq_of_two h1.1 h2.1 (ne_of_mem_erase hc) (mem_of_mem_erase hc) h1.2.1
        (mem_of_mem_erase hc') h2.2.1)
  have hsub : U ⊆ ((A ∪ B)ᶜ).erase x := by
    intro c hc
    obtain ⟨T, hT, hc⟩ := mem_biUnion.1 hc
    have h1 := mem_filter.1 hT
    refine mem_erase.2 ⟨ne_of_mem_erase hc, ?_⟩
    rw [mem_compl, mem_union, not_or]
    exact ⟨disjoint_left.1 h1.2.2 (mem_of_mem_erase hc),
      disjoint_left.1 (h.packing.1 T h1.1).2 (mem_of_mem_erase hc)⟩
  have hxW : x ∈ (A ∪ B)ᶜ := by rw [mem_compl, mem_union, not_or]; exact ⟨hxA, hxB⟩
  have hW := card_erase_add_one hxW
  refine ⟨by have := card_le_card hsub; omega, ?_⟩
  rintro ⟨T, hT, hxT, hTA⟩
  obtain ⟨a, haT, haA⟩ := not_disjoint_iff.1 hTA
  have hax : a ≠ x := fun e ↦ hxA (e ▸ haA)
  -- the third colour of `T`
  have h3 : ((T.erase x).erase a).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hax, haT⟩), card_erase_of_mem hxT, (h.packing.1 T hT).1]
  obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < ((T.erase x).erase a).card)
  have hqa := ne_of_mem_erase hq
  have hqx := ne_of_mem_erase (mem_of_mem_erase hq)
  have hqT := mem_of_mem_erase (mem_of_mem_erase hq)
  have hqU : q ∉ U := by
    intro hqU
    obtain ⟨T', hT', hq'⟩ := mem_biUnion.1 hqU
    have h1 := mem_filter.1 hT'
    have := h.packing.eq_of_two hT h1.1 hqx hqT hxT (mem_of_mem_erase hq') h1.2.1
    exact hTA (this ▸ h1.2.2)
  have hsub' : insert q U ⊆ ((A ∪ B)ᶜ).erase x := by
    refine insert_subset (mem_erase.2 ⟨hqx, ?_⟩) hsub
    rw [mem_compl, mem_union, not_or]
    refine ⟨fun hqA ↦ hxA ?_, disjoint_left.1 (h.packing.1 T hT).2 hqT⟩
    exact h.packing.eq_of_two hT hA hqa hqT haT hqA haA ▸ hxT
  have := card_le_card hsub'
  rw [card_insert_of_notMem hqU] at this
  omega

/-- The triples of `P` which `σ` maps into `P`. -/
def clashes (P : Finset (Finset C)) (σ : Perm C) : Finset (Finset C) :=
  P.filter fun T ↦ T.map σ.toEmbedding ∈ P

/-- Composing `σ` with the exchange of `x` and `p` removes the clash `T ∋ x` and, for a suitable
`p`, creates none. -/
lemma Frame.improve (h : Frame B P) (hA : A ∈ P) {σ : Perm C}
    (h1 : A.map σ.toEmbedding = B) (h2 : B.map σ.toEmbedding = A) {T : Finset C}
    (hT : T ∈ clashes P σ) {x : C} (hxT : x ∈ T) (hx : Touches P A x) :
    ∃ p, p ∉ A ∧ p ∉ B ∧ clashes P (σ * swap x p) ⊂ clashes P σ := by
  obtain ⟨hTP, hTσ⟩ := mem_filter.1 hT
  have mA : ∀ c, σ c ∈ B ↔ c ∈ A := fun c ↦ by rw [← h1]; simp
  have mB : ∀ c, σ c ∈ A ↔ c ∈ B := fun c ↦ by conv_lhs => rw [← h2]
                                               simp
  have mT : ∀ (S : Finset C) c, σ c ∈ S.map σ.toEmbedding ↔ c ∈ S := fun S c ↦ by simp
  -- clashing triples avoid both `A` and `B`
  have hTA : Disjoint T A := by
    rw [disjoint_left]; intro c hc hcA
    exact disjoint_left.1 (h.packing.1 _ hTσ).2 ((mT T c).2 hc) ((mA c).2 hcA)
  have hTB := (h.packing.1 T hTP).2
  have hxA := disjoint_left.1 hTA hxT
  have hxB := disjoint_left.1 hTB hxT
  set W := (A ∪ B)ᶜ with hW
  have memW : ∀ {c}, c ∈ W ↔ c ∉ A ∧ c ∉ B := by
    intro c; rw [hW, mem_compl, mem_union, not_or]
  have hTW : T ⊆ W := fun c hc ↦ memW.2 ⟨disjoint_left.1 hTA hc, disjoint_left.1 hTB hc⟩
  -- the image of a set under the changed permutation
  have im : ∀ p (S : Finset C) c, σ c ∈ S.map (σ * swap x p).toEmbedding ↔ swap x p c ∈ S := by
    intro p S c
    rw [mem_map_equiv]
    change (swap x p).symm (σ.symm (σ c)) ∈ S ↔ _
    rw [symm_apply_apply, symm_swap]
  have im0 : ∀ p (S : Finset C), (x ∈ S ↔ p ∈ S) →
      S.map (σ * swap x p).toEmbedding = S.map σ.toEmbedding := by
    intro p S hS
    ext c; obtain ⟨c, rfl⟩ := σ.surjective c
    rw [im, mT]
    by_cases hcx : c = x
    · subst hcx; rw [swap_apply_left]; exact hS.symm
    by_cases hcp : c = p
    · subst hcp; rw [swap_apply_right]; exact hS
    · rw [swap_apply_of_ne_of_ne hcx hcp]
  -- bad choices of `p`
  let bad1 : Finset C := (W \ T).filter fun p ↦ ∃ S ∈ P, x ∈ S ∧ p ∉ S ∧
    S.map (σ * swap x p).toEmbedding ∈ P ∧ S ≠ T
  let bad2 : Finset C := (W \ T).filter fun p ↦ ∃ S ∈ P, x ∉ S ∧ p ∈ S ∧
    S.map (σ * swap x p).toEmbedding ∈ P
  -- a clash of the changed permutation avoids `A`, `B`, and so does its image
  have av : ∀ p ∈ W, ∀ S ∈ P, S.map (σ * swap x p).toEmbedding ∈ P →
      Disjoint S A ∧ Disjoint (S.map (σ * swap x p).toEmbedding) A := by
    intro p hp S hS hS'
    have hp := memW.1 hp
    constructor
    · rw [disjoint_left]; intro c hc hcA
      refine disjoint_left.1 (h.packing.1 _ hS').2 ((im p S c).2 ?_) ((mA c).2 hcA)
      rwa [swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hcA hxA) (ne_of_mem_of_not_mem hcA hp.1)]
    · rw [disjoint_left]; intro c hc hcA
      obtain ⟨c, rfl⟩ := σ.surjective c
      have hcB := (mB c).1 hcA
      have := (im p S c).1 hc
      rw [swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hcB hxB) (ne_of_mem_of_not_mem hcB hp.2)] at this
      exact disjoint_left.1 (h.packing.1 S hS).2 this hcB
  have two : ∀ S ∈ P, ∀ z ∈ S, ∃ a b, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ∈ S ∧ b ∈ S := by
    intro S hS z hz
    have : (S.erase z).card = 2 := by rw [card_erase_of_mem hz, (h.packing.1 S hS).1]
    obtain ⟨a, b, hab, e⟩ := card_eq_two.1 this
    have ha : a ∈ S.erase z := by rw [e]; simp
    have hb : b ∈ S.erase z := by rw [e]; simp
    exact ⟨a, b, hab, ne_of_mem_erase ha, ne_of_mem_erase hb, mem_of_mem_erase ha,
      mem_of_mem_erase hb⟩
  have hb1 : bad1.card ≤ ((star P A x).erase T).card := by
    choose! S hS using fun p (hp : p ∈ bad1) ↦ (mem_filter.1 hp).2
    refine card_le_card_of_injOn S (fun p hp ↦ ?_) fun p hp p' hp' e ↦ ?_
    · obtain ⟨k1, k2, k3, k4, k5⟩ := hS p hp
      have hpW := (mem_sdiff.1 (mem_filter.1 hp).1).1
      exact mem_coe.2 (mem_erase.2 ⟨k5, mem_filter.2 ⟨k1, k2, (av p hpW _ k1 k4).1⟩⟩)
    · obtain ⟨k1, k2, k3, k4, k5⟩ := hS p hp
      obtain ⟨l1, l2, l3, l4, l5⟩ := hS p' hp'
      rw [← e] at l1 l2 l3 l4
      obtain ⟨a, b, hab, hax, hbx, ha, hb⟩ := two _ k1 x k2
      have q : ∀ r, r ∉ S p → ∀ c ∈ S p, c ≠ x →
          σ c ∈ (S p).map (σ * swap x r).toEmbedding := by
        intro r hr c hc hcx
        rw [im, swap_apply_of_ne_of_ne hcx (ne_of_mem_of_not_mem hc hr)]; exact hc
      have he := h.packing.eq_of_two k4 l4 (σ.injective.ne hab) (q p k3 a ha hax)
        (q p k3 b hb hbx) (q p' l3 a ha hax) (q p' l3 b hb hbx)
      have hm : σ p ∈ (S p).map (σ * swap x p).toEmbedding := by
        rw [im, swap_apply_right]; exact k2
      rw [he, im] at hm
      by_contra hne
      have hpx : p ≠ x := fun e ↦ k3 (e ▸ k2)
      rw [swap_apply_of_ne_of_ne hpx hne] at hm
      exact k3 hm
  have hb2 : bad2.card ≤ ((star P A (σ x)).erase (T.map σ.toEmbedding)).card := by
    choose! S hS using fun p (hp : p ∈ bad2) ↦ (mem_filter.1 hp).2
    refine card_le_card_of_injOn (fun p ↦ (S p).map (σ * swap x p).toEmbedding)
      (fun p hp ↦ ?_) fun p hp p' hp' e ↦ ?_
    · obtain ⟨k1, k2, k3, k4⟩ := hS p hp
      have hpWT := mem_sdiff.1 (mem_filter.1 hp).1
      refine mem_coe.2 (mem_erase.2 ⟨fun e ↦ ?_, mem_filter.2 ⟨k4, ?_, (av p hpWT.1 _ k1 k4).2⟩⟩)
      · obtain ⟨a, b, hab, hax, hbx, ha, hb⟩ := two _ hTP x hxT
        have q : ∀ c ∈ T, c ≠ x → c ∈ S p := by
          intro c hc hcx
          have := (mT T c).2 hc
          rwa [← e, im, swap_apply_of_ne_of_ne hcx (ne_of_mem_of_not_mem hc hpWT.2)] at this
        have := h.packing.eq_of_two hTP k1 hab ha hb (q a ha hax) (q b hb hbx)
        exact k2 (this ▸ hxT)
      · rw [im, swap_apply_left]; exact k3
    · obtain ⟨k1, k2, k3, k4⟩ := hS p hp
      obtain ⟨l1, l2, l3, l4⟩ := hS p' hp'
      simp only at e
      obtain ⟨a, b, hab, hap, hbp, ha, hb⟩ := two _ k1 p k3
      have q : ∀ c ∈ S p, c ≠ p → c ∈ S p' ∧ c ≠ p' := by
        intro c hc hcp
        have hcx : c ≠ x := ne_of_mem_of_not_mem hc k2
        have h5 : σ c ∈ (S p).map (σ * swap x p).toEmbedding := by
          rw [im, swap_apply_of_ne_of_ne hcx hcp]; exact hc
        rw [e, im] at h5
        have hcp' : c ≠ p' := by
          rintro rfl; rw [swap_apply_right] at h5; exact l2 h5
        rw [swap_apply_of_ne_of_ne hcx hcp'] at h5
        exact ⟨h5, hcp'⟩
      have hSS := h.packing.eq_of_two k1 l1 hab ha hb (q a ha hap).1 (q b hb hbp).1
      by_contra hne
      have := (q p' (hSS ▸ l3) (Ne.symm hne)).2
      exact this rfl
  -- there are enough candidates
  have hcand : (bad1 ∪ bad2).card < (W \ T).card := by
    have hσT : T.map σ.toEmbedding ∈ star P A (σ x) := by
      refine mem_filter.2 ⟨hTσ, (mT T x).2 hxT, ?_⟩
      rw [disjoint_left]; intro c hc hcA
      obtain ⟨c, rfl⟩ := σ.surjective c
      exact disjoint_left.1 hTB ((mT T c).1 hc) ((mB c).1 hcA)
    have hTs : T ∈ star P A x := mem_filter.2 ⟨hTP, hxT, hTA⟩
    have c1 := (h.star_card hA hxA hxB).2 hx
    have c2 := (h.star_card hA (x := σ x) (fun e ↦ hxB ((mB x).1 e)) fun e ↦ hxA ((mA x).1 e)).1
    rw [← hW] at c1 c2
    rw [card_erase_of_mem hTs] at hb1
    rw [card_erase_of_mem hσT] at hb2
    have p1 := card_pos.2 ⟨_, hTs⟩
    have p2 := card_pos.2 ⟨_, hσT⟩
    have c3 := card_sdiff_add_card_eq_card hTW
    rw [(h.packing.1 T hTP).1] at c3
    have := card_union_le bad1 bad2
    omega
  obtain ⟨p, hp, hpb⟩ := exists_mem_notMem_of_card_lt_card hcand
  obtain ⟨hpW, hpT⟩ := mem_sdiff.1 hp
  rw [mem_union, not_or] at hpb
  have hTnot : T ∉ clashes P (σ * swap x p) := by
    intro hh
    have hh := (mem_filter.1 hh).2
    obtain ⟨a, b, hab, hax, hbx, ha, hb⟩ := two _ hTP x hxT
    have q : ∀ c ∈ T, c ≠ x → σ c ∈ T.map (σ * swap x p).toEmbedding := by
      intro c hc hcx
      rw [im, swap_apply_of_ne_of_ne hcx (ne_of_mem_of_not_mem hc hpT)]; exact hc
    have he := h.packing.eq_of_two hh hTσ (σ.injective.ne hab) (q a ha hax) (q b hb hbx)
      ((mT T a).2 ha) ((mT T b).2 hb)
    have : σ p ∈ T.map (σ * swap x p).toEmbedding := by rw [im, swap_apply_right]; exact hxT
    rw [he, mT] at this
    exact hpT this
  refine ⟨p, (memW.1 hpW).1, (memW.1 hpW).2, ⟨fun S hS ↦ ?_, fun hh ↦ hTnot (hh hT)⟩⟩
  obtain ⟨hSP, hS'⟩ := mem_filter.1 hS
  by_cases hxS : x ∈ S <;> by_cases hpS : p ∈ S
  · rw [im0 p S (iff_of_true hxS hpS)] at hS'; exact mem_filter.2 ⟨hSP, hS'⟩
  · by_cases hST : S = T
    · exact absurd (hST ▸ hS) hTnot
    · exact absurd (mem_filter.2 ⟨hp, S, hSP, hxS, hpS, hS', hST⟩) hpb.1
  · exact absurd (mem_filter.2 ⟨hp, S, hSP, hxS, hpS, hS'⟩) hpb.2
  · rw [im0 p S (iff_of_false hxS hpS)] at hS'; exact mem_filter.2 ⟨hSP, hS'⟩

omit [Fintype C] in
/-- Some permutation of the colours exchanges two disjoint triples. -/
lemma exists_perm_exchange (hA : A.card = 3) (hB : B.card = 3) (hAB : Disjoint A B) :
    ∃ σ : Perm C, A.map σ.toEmbedding = B ∧ B.map σ.toEmbedding = A := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hA
  obtain ⟨a', b', c', hab', hac', hbc', rfl⟩ := card_eq_three.1 hB
  simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
    not_or] at hAB
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8, h9⟩ := hAB
  refine ⟨swap a a' * swap b b' * swap c c', ?_, ?_⟩ <;>
    simp [map_insert, Perm.mul_apply, swap_apply_def, *, Ne.symm, eq_comm]

/-- **Disjoint copies.** For a triple `A` of a maximum packing `P` avoiding `B` there is a
permutation of the colours which exchanges `A` and `B` and maps no triple of `P` into `P`. -/
theorem Frame.exists_perm_disjoint (h : Frame B P) (hA : A ∈ P) :
    ∃ σ : Perm C, A.map σ.toEmbedding = B ∧ B.map σ.toEmbedding = A ∧
      ∀ T ∈ P, T.map σ.toEmbedding ∉ P := by
  obtain ⟨σ₀, h0⟩ := exists_perm_exchange (h.packing.1 A hA).1 h.card (h.packing.1 A hA).2
  obtain ⟨σ, hσ, hmin⟩ := exists_min_image
    (univ.filter fun σ : Perm C ↦ A.map σ.toEmbedding = B ∧ B.map σ.toEmbedding = A)
    (fun σ ↦ (clashes P σ).card) ⟨σ₀, mem_filter.2 ⟨mem_univ _, h0⟩⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hσ
  refine ⟨σ, h1, h2, fun T hT hTσ ↦ ?_⟩
  have hTc : T ∈ clashes P σ := mem_filter.2 ⟨hT, hTσ⟩
  have hTA : ∀ c ∈ T, c ∉ A := by
    intro c hc hcA
    refine disjoint_left.1 (h.packing.1 _ hTσ).2 (mem_map_of_mem _ hc) ?_
    rw [← h1]; exact mem_map_of_mem _ hcA
  have hTB : ∀ c ∈ T, c ∉ B := fun _ hc ↦ disjoint_left.1 (h.packing.1 T hT).2 hc
  obtain ⟨x, y, z, hxy, -, -, e⟩ := card_eq_three.1 (h.packing.1 T hT).1
  have hxT : x ∈ T := by rw [e]; simp
  have hyT : y ∈ T := by rw [e]; simp
  obtain ⟨x, hxT, hx⟩ : ∃ x ∈ T, Touches P A x :=
    (h.touches hA hxy (hTA x hxT) (hTA y hyT) (hTB x hxT) (hTB y hyT)).elim
      (fun hh ↦ ⟨x, hxT, hh⟩) fun hh ↦ ⟨y, hyT, hh⟩
  obtain ⟨p, hpA, hpB, hlt⟩ := h.improve hA h1 h2 hTc hxT hx
  have fix : ∀ S : Finset C, x ∉ S → p ∉ S →
      S.map (σ * swap x p).toEmbedding = S.map σ.toEmbedding := by
    intro S hxS hpS
    rw [map_eq_image, map_eq_image]
    refine image_congr fun c hc ↦ ?_
    change σ (swap x p c) = σ c
    rw [swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hc hxS) (ne_of_mem_of_not_mem hc hpS)]
  have := hmin (σ * swap x p) (mem_filter.2 ⟨mem_univ _,
    (fix A (hTA x hxT) hpA).trans h1, (fix B (hTB x hxT) hpB).trans h2⟩)
  exact absurd (card_lt_card hlt) (not_lt.2 this)

end TTone
