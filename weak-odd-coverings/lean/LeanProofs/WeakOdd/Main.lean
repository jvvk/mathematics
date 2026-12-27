import LeanProofs.WeakOdd.Clauses
import LeanProofs.WeakOdd.Split

/-! # Every digraph has a weak-odd covering with two colours

Question 4.2 of Hernández-Cruz, Petruševski and Škrekovski (Ars Math. Contemp. 22 (2022) P2.05).
Loops and parallel arcs are allowed. Each arc receives a nonempty set of colours, and at every
vertex one colour appears an odd number of times on each nonempty semi-cut. -/

set_option linter.unusedSectionVars false

namespace WeakOdd
open scoped Classical
open Finset

variable {V A : Type*} [Fintype V] [Fintype A] {s t : A → V}

lemma exists_adj {x y : V × Bool} (h : (G s t).Reachable x y) (hne : x ≠ y) :
    ∃ q, (G s t).Adj x q := by
  obtain ⟨o, ho, -, -⟩ := exists_parent h.symm hne
  exact ⟨o, ho.symm⟩

lemma fst_ne (hl : ∀ a, s a ≠ t a) {x y : V × Bool} {a : A} (hxy : x ≠ y)
    (hx : Inc s t x a) (hy : Inc s t y a) : x.1 ≠ y.1 := by
  have h := G_sign hxy hx hy
  intro e; unfold Inc at hx hy; rw [h] at hy
  have := hl a
  cases hb : x.2 <;> simp [hb] at hx hy <;> simp_all

lemma OK.trans {d : V × Bool → ZMod 2} {x y : V × Bool} {c : V → Bool}
    (h : (G s t).Reachable x y) (hy : OK s t d y c) : OK s t d x c := by
  obtain ⟨φ, h1, h2⟩ := hy
  exact ⟨φ, h1, fun k hk ha ↦ h2 k (h.symm.trans hk) ha⟩

/-- Each component either imposes one clause on the colouring, or can be settled by
recolouring vertices that no other component uses. -/
lemma component (hl : ∀ a, s a ≠ t a) (d : V × Bool → ZMod 2)
    (hd : ∀ h, d h = 0 → ∀ a, ¬ Inc s t (h.1, !h.2) a) (x : V × Bool) :
    (∃ C : Clause V, C.Proper ∧ (∀ v, C.Mem v → ∃ b, (G s t).Reachable x (v, b)) ∧
      (C.Degen → ∀ v, C.Mem v → ∀ b, (G s t).Reachable x (v, b)) ∧
      ∀ c, C.Sat c → OK s t d x c) ∨
    ∀ c : V → Bool, ∃ c' : V → Bool, (∀ v, c' v ≠ c v → ∀ b, (∃ a, Inc s t (v, b) a) →
      (G s t).Reachable x (v, b)) ∧ OK s t d x c' := by
  by_cases hiso : ∃ y, (G s t).Adj x y
  swap
  · refine Or.inr fun c ↦ ⟨c, fun v h ↦ absurd rfl h, fun _ _ ↦ 1, fun _ ↦ ⟨true, by simp⟩, ?_⟩
    rintro h hr ⟨a, ha⟩
    have hhx : h = x := by
      by_contra hne; exact hiso (exists_adj hr (Ne.symm hne))
    subst hhx
    have hne : h ≠ ((if h.2 then t a else s a), !h.2) := fun e ↦ by
      have := congrArg Prod.snd e; simp at this
    exact absurd ⟨_, hne, a, ha, by unfold Inc; cases h.2 <;> simp⟩ hiso
  obtain ⟨y, hy⟩ := hiso
  obtain ⟨z₁, h1x, h1r, h1n⟩ := exists_noncut hy
  obtain ⟨p, hp⟩ := exists_adj h1r.symm h1x
  obtain ⟨z₂, h21, h2r, h2n⟩ := exists_noncut hp
  have h2r' := h1r.trans h2r
  -- an even noncut half
  have even : ∀ z, (G s t).Reachable x z → Noncut s t z → (∃ q, (G s t).Adj z q) → d z = 0 →
      ∀ c : V → Bool, ∃ c' : V → Bool, (∀ v, c' v ≠ c v → ∀ b, (∃ a, Inc s t (v, b) a) →
        (G s t).Reachable x (v, b)) ∧ OK s t d x c' := by
    rintro z hr hn ⟨q, hzq, f, hf, hq⟩ h0 c
    obtain ⟨b, hb⟩ := ok_of_even hf hq (fst_ne hl hzq hf hq) hn h0 (fun h hh hne e ↦ by
      obtain ⟨o, -, a, ha, -⟩ := exists_adj hh.symm hne
      refine hd z h0 a ?_
      have : h = (z.1, !z.2) := Prod.ext e (by
        have : h.2 ≠ z.2 := fun e' ↦ hne (Prod.ext e e')
        revert this; cases h.2 <;> cases z.2 <;> simp)
      rwa [← this]) c
    refine ⟨_, fun v hv b' ⟨a, ha⟩ ↦ ?_, hb.trans hr⟩
    have hvz : v = z.1 := by
      by_contra hne; exact hv (Function.update_of_ne hne _ _)
    subst hvz
    by_cases hbz : b' = z.2
    · subst hbz; exact hr
    · have : b' = !z.2 := by revert hbz; cases b' <;> cases z.2 <;> simp
      subst this; exact absurd ha (hd z h0 a)
  have a1 := exists_adj h2r h21.symm
  have a2 := exists_adj h2r.symm h21
  rcases zmod2 (d z₁) with d1 | d1
  · exact Or.inr (even z₁ h1r h1n a1 d1)
  rcases zmod2 (d z₂) with d2 | d2
  · exact Or.inr (even z₂ h2r' h2n a2 d2)
  by_cases hA : ∃ p₁ p₂, (G s t).Adj z₁ p₁ ∧ (G s t).Adj z₂ p₂ ∧ (p₁ ≠ z₂ ∨ p₂ ≠ z₁)
  · obtain ⟨p₁, p₂, e1, e2, hne⟩ := hA
    have r1 := h1r.trans e1.reachable
    have r2 := h2r'.trans e2.reachable
    obtain ⟨n1, f₁, f1z, f1p⟩ := e1
    obtain ⟨n2, f₂, f2z, f2p⟩ := e2
    have s1 := G_sign n1 f1z f1p
    have s2 := G_sign n2 f2z f2p
    have two : ∀ {h k : V × Bool}, (G s t).Reachable x h → (G s t).Reachable x k →
        h.1 = k.1 → h ≠ k → ∀ b, (G s t).Reachable x (h.1, b) := by
      intro h k hh hk e hne b
      by_cases hb : b = h.2
      · subst hb; exact hh
      · have : (h.1, b) = k := Prod.ext e (by
          have : h.2 ≠ k.2 := fun e' ↦ hne (Prod.ext e e')
          revert this hb; cases h.2 <;> cases k.2 <;> cases b <;> simp)
        rw [this]; exact hk
    refine Or.inl ⟨⟨z₁.1, p₁.1, z₂.1, p₂.1⟩, ⟨fst_ne hl n1 f1z f1p, fst_ne hl n2 f2z f2p⟩,
      ?_, ?_, ?_⟩
    · rintro v (rfl | rfl | rfl | rfl)
      exacts [⟨_, h1r⟩, ⟨_, r1⟩, ⟨_, h2r'⟩, ⟨_, r2⟩]
    · rintro (⟨g1, g2⟩ | ⟨g1, g2⟩) <;> simp only at g1 g2
      · have hpp : p₁ ≠ p₂ := fun e ↦ h21 (Prod.ext g1.symm (by
          rw [e, s2] at s1; revert s1; cases z₁.2 <;> cases z₂.2 <;> simp))
        have t1 := two h1r h2r' g1 h21.symm
        have t2 := two r1 r2 g2 hpp
        rintro v (rfl | rfl | rfl | rfl)
        exacts [t1, t2, fun b ↦ g1 ▸ t1 b, fun b ↦ g2 ▸ t2 b]
      · have hzp : z₁ ≠ p₂ := fun e ↦ by
          rcases hne with hne | hne
          · exact hne (Prod.ext g2 (by
              rw [s1, e, s2]; cases z₂.2 <;> simp))
          · exact hne e.symm
        have hpz : p₁ ≠ z₂ := fun e ↦ hzp (Prod.ext g1 (by
          rw [s2, ← e, s1]; cases z₁.2 <;> simp))
        have t1 := two h1r r2 g1 hzp
        have t2 := two r1 h2r' g2 hpz
        rintro v (rfl | rfl | rfl | rfl)
        exacts [t1, t2, fun b ↦ g2 ▸ t2 b, fun b ↦ g1 ▸ t1 b]
    · rintro c (hc | hc)
      · exact (ok_of_ne f1z f1p h1n d1 hc).trans h1r
      · exact (ok_of_ne f2z f2p h2n d2 hc).trans h2r'
  · push Not at hA
    obtain ⟨p₁, e1⟩ := a1
    obtain ⟨p₂, e2⟩ := a2
    have b1 : ∀ q, (G s t).Adj z₁ q → q = z₂ := fun q hq ↦ (hA q p₂ hq e2).1
    have b2 : ∀ q, (G s t).Adj z₂ q → q = z₁ := fun q hq ↦ (hA p₁ q e1 hq).2
    have hall : ∀ h, (G s t).Reachable z₁ h → h = z₁ ∨ h = z₂ := by
      intro h hr
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact Or.inl rfl
      | tail _ hbc ih =>
        rcases ih with rfl | rfl
        · exact Or.inr (b1 _ hbc)
        · exact Or.inl (b2 _ hbc)
    have e := b1 _ e1; subst e
    obtain ⟨-, f, hf, hq⟩ := e1
    exact Or.inr fun c ↦ ⟨c, fun v h ↦ absurd rfl h,
      (ok_two hf hq h1n d1 d2 hall c).trans h1r⟩

/-- The loopless case, with prescribed parities. -/
theorem loopless (hl : ∀ a, s a ≠ t a) (d : V × Bool → ZMod 2)
    (hd : ∀ h, d h = 0 → ∀ a, ¬ Inc s t (h.1, !h.2) a) :
    ∃ (c : V → Bool) (φ : A → Bool → ZMod 2), Nonzero φ ∧
      ∀ h, (∃ a, Inc s t h a) → sumAt s t φ c h = d h := by
  let mk := (G s t).connectedComponentMk
  let T : (G s t).ConnectedComponent → Clause V → Prop := fun K C ↦
    C.Proper ∧ (∀ v, C.Mem v → ∃ b, mk (v, b) = K) ∧
      (C.Degen → ∀ v, C.Mem v → ∀ b, mk (v, b) = K) ∧
      ∀ c, C.Sat c → ∃ φ, Nonzero φ ∧ ∀ h, mk h = K → (∃ a, Inc s t h a) → sumAt s t φ c h = d h
  have hcomp : ∀ K, (∃ C, T K C) ∨ ∀ c : V → Bool, ∃ c' : V → Bool,
      (∀ v, c' v ≠ c v → ∀ b, (∃ a, Inc s t (v, b) a) → mk (v, b) = K) ∧
      ∃ φ, Nonzero φ ∧ ∀ h, mk h = K → (∃ a, Inc s t h a) → sumAt s t φ c' h = d h := by
    intro K
    induction K using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      have e : ∀ h, mk h = (G s t).connectedComponentMk x ↔ (G s t).Reachable x h := fun h ↦
        ⟨fun h' ↦ (SimpleGraph.ConnectedComponent.eq.mp h').symm,
          fun h' ↦ SimpleGraph.ConnectedComponent.eq.mpr h'.symm⟩
      simp only [T, e]
      exact component hl d hd x
  have : Fintype (G s t).ConnectedComponent := Fintype.ofFinite _
  let S := univ.filter fun K ↦ ∃ C, T K C
  let cl : S → Clause V := fun K ↦ (mem_filter.mp K.2).2.choose
  have hcl : ∀ K, T K.1 (cl K) := fun K ↦ (mem_filter.mp K.2).2.choose_spec
  let L := (univ : Finset S).toList.map cl
  have hocc : ∀ v, occ L v = #{K : S | (cl K).Mem v} := by
    intro v
    simp only [occ, L, List.countP_map]
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
    congr 1; ext; simp
  obtain ⟨c, hc⟩ := exists_colouring L.length L rfl
    (by simp only [L, List.mem_map]; rintro _ ⟨K, -, rfl⟩; exact (hcl K).1)
    (by
      intro v; rw [hocc]
      calc #{K : S | (cl K).Mem v} ≤ #((univ : Finset Bool).image fun b ↦ mk (v, b)) := by
            refine card_le_card_of_injOn (fun K ↦ K.1) ?_ Subtype.val_injective.injOn
            intro K hK
            obtain ⟨b, hb⟩ := (hcl K).2.1 v (by simpa using hK)
            exact mem_coe.mpr (mem_image.mpr ⟨b, mem_univ _, hb⟩)
        _ ≤ 2 := card_image_le.trans (by simp))
    (by
      simp only [L, List.mem_map]
      rintro _ ⟨K, -, rfl⟩ hdg v hv
      rw [hocc, card_le_one]
      have := (hcl K).2.2.1 hdg v hv
      have key : ∀ K' : S, (cl K').Mem v → K' = K := fun K' hK' ↦ by
        obtain ⟨b, hb⟩ := (hcl K').2.1 v hK'
        exact Subtype.ext (hb.symm.trans (this b))
      intro a ha b hb
      rw [key a (by simpa using ha), key b (by simpa using hb)])
  have hloc : ∀ K, ∃ c' : V → Bool,
      (∀ v, c' v ≠ c v → ∀ b, (∃ a, Inc s t (v, b) a) → mk (v, b) = K) ∧
      ∃ φ, Nonzero φ ∧ ∀ h, mk h = K → (∃ a, Inc s t h a) → sumAt s t φ c' h = d h := by
    intro K
    by_cases hK : ∃ C, T K C
    · let K' : S := ⟨K, by simpa [S] using hK⟩
      exact ⟨c, fun v h ↦ absurd rfl h,
        (hcl K').2.2.2 c (hc _ (List.mem_map.mpr ⟨K', by simp, rfl⟩))⟩
    · exact (hcomp K).resolve_left hK c
  choose c' hc' φ hφ hsum using hloc
  let e : V → Bool := fun v ↦ if ∃ K, c' K v ≠ c v then !c v else c v
  have he : ∀ h, (∃ a, Inc s t h a) → c' (mk h) h.1 = e h.1 := by
    intro h ha
    by_cases hv : ∃ K, c' K h.1 ≠ c h.1
    · simp only [e, ite_eq_left hv]
      obtain ⟨K, hK⟩ := hv
      rw [hc' K h.1 hK h.2 ha]
      revert hK; cases c' K h.1 <;> cases c h.1 <;> simp
    · simp only [e, ite_eq_right hv]
      push Not at hv; exact hv _
  refine ⟨e, fun a ↦ φ (mk (s a, true)) a, fun a ↦ hφ _ a, fun h ha ↦ ?_⟩
  rw [← hsum (mk h) h rfl ha]; symm
  refine sumAt_congr (he h ha) fun a hia ↦ ?_
  have : mk (s a, true) = mk h := by
    by_cases hh : h = (s a, true)
    · rw [hh]
    · exact SimpleGraph.ConnectedComponent.eq.mpr
        (SimpleGraph.Adj.reachable ⟨Ne.symm hh, a, by simp [Inc], hia⟩)
  rw [this]

/-- Every finite digraph, with loops and parallel arcs allowed, has a weak-odd covering with two
colours: arcs get nonempty colour sets, and each vertex has one colour that occurs an odd
number of times on each of its nonempty semi-cuts (arcs leaving it, arcs entering it). -/
theorem weak_odd_covering {V A : Type*} [Finite V] [Fintype A] (s t : A → V) :
    ∃ φ : A → Finset (Fin 2), (∀ a, (φ a).Nonempty) ∧ ∀ v, ∃ i,
      ((∃ a, s a = v) → Odd #{a | s a = v ∧ i ∈ φ a}) ∧
      ((∃ a, t a = v) → Odd #{a | t a = v ∧ i ∈ φ a}) := by
  have := Fintype.ofFinite V
  let A' := {a // s a ≠ t a}
  let s' : A' → V := fun a ↦ s a
  let t' : A' → V := fun a ↦ t a
  let P : V → Prop := fun v ↦ ∀ b, ∃ a, Inc s' t' (v, b) a
  let d : V × Bool → ZMod 2 := fun h ↦ if (∃ a, s a = t a ∧ s a = h.1) ∧ ¬ P h.1 ∧
    (∃ a, Inc s' t' h a) then 0 else 1
  obtain ⟨c, φ, hφ, hsum⟩ := loopless (s := s') (t := t') (fun a ↦ a.2) d (by
    intro h h0 a ha
    simp only [d, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at h0
    refine h0.2.1 fun b ↦ ?_
    by_cases hb : b = h.2
    · subst hb; exact h0.2.2
    · have : b = !h.2 := by revert hb; cases b <;> cases h.2 <;> simp
      subst this; exact ⟨a, ha⟩)
  let ℓ : V → A → Prop := fun v a ↦ ∃ h : ∃ a, s a = t a ∧ s a = v, a = h.choose
  let ψ : A → Bool → ZMod 2 := fun a b ↦ if h : s a ≠ t a then φ ⟨a, h⟩ b else
    if b ≠ c (s a) then 1 else if ℓ (s a) a ∧ ¬ P (s a) then 1 else 0
  have hψ : Nonzero ψ := fun a ↦ by
    by_cases h : s a ≠ t a
    · obtain ⟨b, hb⟩ := hφ ⟨a, h⟩; exact ⟨b, by simpa [ψ, h] using hb⟩
    · exact ⟨!c (s a), by simp [ψ, not_not.mp h]⟩
  have main : ∀ h, (∃ a, Inc s t h a) → sumAt s t ψ c h = 1 := by
    rintro h ⟨a₀, ha₀⟩
    have split : sumAt s t ψ c h = sumAt s' t' φ c h +
        ∑ a : {a // ¬ s a ≠ t a}, if s a = h.1 then
          (if ℓ h.1 a ∧ ¬ P h.1 then (1 : ZMod 2) else 0) else 0 := by
      unfold sumAt
      rw [← Fintype.sum_subtype_add_sum_subtype (fun a ↦ s a ≠ t a)]
      congr 1
      · refine sum_congr rfl fun a _ ↦ ?_
        have : Inc s t h a ↔ Inc s' t' h a := Iff.rfl
        simp only [this, ψ, dite_eq_left a.2]
      · refine sum_congr rfl fun a _ ↦ ?_
        have ha : s a.1 = t a.1 := not_not.mp a.2
        have : Inc s t h a ↔ s a = h.1 := by unfold Inc; rw [← ha]; simp
        simp only [this]
        split_ifs with h1 h2 <;> simp [ψ, ha] <;> simp_all
    rw [split]
    by_cases hloop : ∃ a, s a = t a ∧ s a = h.1
    · have hsp := hloop.choose_spec
      by_cases hP : P h.1
      · rw [hsum h (hP h.2)]; simp [d, hP]
      · rw [Fintype.sum_eq_single ⟨hloop.choose, not_not.mpr hsp.1⟩ (by
          rintro ⟨a, ha⟩ hne
          have : ¬ ℓ h.1 a := by rintro ⟨_, e⟩; exact hne (Subtype.ext e)
          simp [this])]
        have hℓ : ℓ h.1 hloop.choose := ⟨hloop, rfl⟩
        simp only [hsp.2, hℓ, hP, not_false_eq_true, and_self, ite_true]
        by_cases hi : ∃ a, Inc s' t' h a
        · rw [hsum h hi]; simp only [d, hloop, hP, hi]; simp
        · push Not at hi
          have : sumAt s' t' φ c h = 0 := by unfold sumAt; simp [hi]
          rw [this, zero_add]
    · have hi : ∃ a, Inc s' t' h a := by
        refine ⟨⟨a₀, fun e ↦ hloop ⟨a₀, e, ?_⟩⟩, ha₀⟩
        unfold Inc at ha₀; rw [← e] at ha₀; simpa using ha₀
      rw [hsum h hi, sum_eq_zero, add_zero]
      · simp [d, hloop]
      · rintro ⟨a, ha⟩ -
        rw [ite_eq_right fun e ↦ hloop ⟨a, not_not.mp ha, e⟩]
  let col : Fin 2 → Bool := fun i ↦ i = 1
  have odd : ∀ h, (∃ a, Inc s t h a) → ∀ i, col i = c h.1 →
      Odd #{a | Inc s t h a ∧ i ∈ ({i | ψ a (col i) = 1} : Finset (Fin 2))} := by
    intro h ha i hi
    rw [← ZMod.natCast_eq_one_iff_odd]
    refine Eq.trans ?_ (main h ha)
    unfold sumAt
    rw [Finset.natCast_card_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases h1 : Inc s t h a <;> simp only [h1, true_and, false_and, ite_true, ite_false]
    simp only [mem_filter, mem_univ, true_and, hi]
    rcases zmod2 (ψ a (c h.1)) with e | e <;> simp [e]
  refine ⟨fun a ↦ {i | ψ a (col i) = 1}, fun a ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hψ a
    refine ⟨if b then 1 else 0, ?_⟩
    have : col (if b then 1 else 0) = b := by cases b <;> simp [col]
    simpa [this] using (zmod2 _).resolve_left hb
  · refine ⟨if c v then 1 else 0, fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have := odd (v, true) (by simpa [Inc] using ha) (if c v then 1 else 0)
        (by cases c v <;> simp [col])
      simpa [Inc] using this
    · have := odd (v, false) (by simpa [Inc] using ha) (if c v then 1 else 0)
        (by cases c v <;> simp [col])
      simpa [Inc] using this

end WeakOdd

