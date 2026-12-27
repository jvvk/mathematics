import LeanProofs.CubeTiling.Gadget
import LeanProofs.CubeTiling.Robust

/-!
# Proposition 6.1: the reserve
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

theorem notBoth {α : Type*} {s t : Finset α} (h : Disjoint s t) (a : α) (h1 : a ∈ s) (h2 : a ∈ t) :
    False := Finset.disjoint_left.1 h h1 h2

set_option maxHeartbeats 1000000 in
/-- **Proposition 6.1.** A family of groups that can be completed by every subset of `X` of the
right size. -/
theorem Env.reserve {R : ZMod M → ℝ} {r ω : ℝ} {H : Finset (ZMod M)} {A B : Fin m → ZMod M}
    {E0 μ : ℝ} (V : Env R r ω H A B E0 μ) (u b : ℕ) (hu : 3 ≤ u) (hb : 8 * b ≤ u)
    (X : Finset (ZMod M)) (hXH : X ⊆ H) (hX : #X = u) (hH : 8 * u ≤ #H)
    (hF : 16 * (E0 + 4000 * u) + 320 < (r ^ 8 - ω) * M) (hU : 2000 * (u : ℝ) + 1 + 7 * μ < m) :
    ∃ (G : Finset (Fin m)) (Z : Finset (ZMod M)), #G ≤ 400 * u ∧ Z ⊆ H \ X ∧
      ∀ X' ⊆ X, #X' = u - 4 * b → Cov A B G (X' ∪ Z) := by
  classical
  have hμ : 0 ≤ μ := (Nat.cast_nonneg _).trans (V.multB 0)
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * u + 4 * b := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 3 * u := ⟨_, rfl⟩
  obtain ⟨E, hE, hrob⟩ := robust u y n (by omega) (by omega) (by omega) (by omega)
  have hE' : #E ≤ 195 * u := by omega
  -- names for the slots of `X`, of `Y`, and the dummies
  obtain ⟨S, hSH, hS⟩ := Finset.exists_subset_card_eq (s := H \ X) (n := y + n) (by
    have := Finset.le_card_sdiff X H; omega)
  let sX : Fin u ≃ X := (Finset.equivFinOfCardEq hX).symm
  let ψ : Fin y ⊕ Fin n ≃ S := Fintype.equivOfCardEq (by simp [hS])
  let sl : Fin u ⊕ Fin y → ZMod M := Sum.elim (fun a => sX a) fun a => ψ (Sum.inl a)
  let dl : Fin n → ZMod M := fun l => ψ (Sum.inr l)
  let Res := X ∪ S
  have hSX : ∀ s ∈ S, s ∈ H ∧ s ∉ X := fun s hs => mem_sdiff.1 (hSH hs)
  have hResH : Res ⊆ H := union_subset hXH fun s hs => (hSX s hs).1
  have slRes : ∀ s, sl s ∈ Res := by
    rintro (a | a)
    · exact mem_union_left _ (sX a).2
    · exact mem_union_right _ (ψ (Sum.inl a)).2
  have dlS : ∀ l, dl l ∈ S := fun l => (ψ (Sum.inr l)).2
  have dlRes : ∀ l, dl l ∈ Res := fun l => mem_union_right _ (dlS l)
  have slinj : Function.Injective sl := by
    rintro (a | a) (a' | a') h
    · rw [sX.injective (Subtype.ext h)]
    · exact absurd (sX a).2 (by rw [show (sX a : ZMod M) = ψ (Sum.inl a') from h]; exact (hSX _ (ψ _).2).2)
    · exact absurd (sX a').2 (by rw [show (sX a' : ZMod M) = ψ (Sum.inl a) from h.symm]; exact (hSX _ (ψ _).2).2)
    · exact congrArg Sum.inr (Sum.inl_injective (ψ.injective (Subtype.ext h)))
  have dlinj : Function.Injective dl := fun a a' h => Sum.inr_injective (ψ.injective (Subtype.ext h))
  have sldl : ∀ s l, sl s ≠ dl l := by
    rintro (a | a) l h
    · exact (hSX _ (dlS l)).2 (h ▸ (sX a).2)
    · exact absurd (ψ.injective (Subtype.ext h)) (by simp)
  have hRes : #Res ≤ 7 * u := by
    have := Finset.card_union_le X S; simp only [Res]; omega
  choose hh hhs using V.even
  have rs : ∀ s, rep (2 * hh (sl s)) = sl s := fun s => (hhs _).trans (V.Hrep _ (hResH (slRes s)))
  have rd : ∀ l, rep (2 * hh (dl l)) = dl l := fun l => (hhs _).trans (V.Hrep _ (hResH (dlRes l)))
  have toR : ∀ F : Finset (Fin m ⊕ ZMod M), #F.toRight ≤ #F := fun F => Finset.card_toRight_le
  have toL : ∀ F : Finset (Fin m ⊕ ZMod M), #F.toLeft ≤ #F := fun F => Finset.card_toLeft_le
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  haveI : Nonempty (Fin m) := by
    refine ⟨⟨0, ?_⟩⟩
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  -- the central groups
  let xx : Fin m × ZMod M → ZMod M := fun a => -1 - B a.1 - 2 * a.2
  let C := E.image fun e => hh (sl e.2) - hh (dl e.1)
  have hC : #C ≤ 195 * u := Finset.card_image_le.trans hE'
  obtain ⟨g, hg, hgd⟩ := greedy (univ : Finset (Fin n)) 3
    (fun _ (a : Fin m × ZMod M) => a.2 ∉ C ∧ rep (xx a) ∈ H \ Res ∧ rep (A a.1 - xx a) ∈ H \ Res ∧
      rep (xx a) ≠ rep (A a.1 - xx a))
    (fun _ a => ({a.1} : Finset (Fin m)).disjSum {rep (xx a), rep (A a.1 - xx a)})
    (fun _ a _ => by
      rw [Finset.card_disjSum, Finset.card_singleton]
      have := Finset.card_le_two (a := rep (xx a)) (b := rep (A a.1 - xx a)); omega)
    (fun l _ F hFc => by
      rw [Finset.card_univ, Fintype.card_fin] at hFc
      obtain ⟨i, hi, -, -⟩ := V.pick F.toLeft ∅ ∅ (by
        have : (#F.toLeft : ℝ) ≤ 9 * u := by exact_mod_cast (toL F).trans (by omega)
        simp only [Finset.card_empty, Nat.cast_zero, add_zero, mul_zero]; linarith)
      obtain ⟨c, c0, c1, c2, c3⟩ := V.centre i (Res ∪ F.toRight) C (by
        have h1 : #(Res ∪ F.toRight) ≤ 16 * u := by
          have := Finset.card_union_le Res F.toRight; have := toR F; omega
        have h1' : (#(Res ∪ F.toRight) : ℝ) ≤ 16 * u := by exact_mod_cast h1
        have h2' : (#C : ℝ) ≤ 195 * u := by exact_mod_cast hC
        linarith)
      simp only [mem_sdiff, mem_union, not_or] at c1 c2
      refine ⟨(i, c), ⟨c0, mem_sdiff.2 ⟨c1.1, c1.2.1⟩, mem_sdiff.2 ⟨c2.1, c2.2.1⟩, c3⟩, ?_⟩
      rw [Finset.disjoint_left]
      rintro (v | v) hv hvF
      · rw [Finset.inl_mem_disjSum, mem_singleton] at hv
        have hv : v = i := hv
        exact hi (Finset.mem_toLeft.2 (hv ▸ hvF))
      · rw [Finset.inr_mem_disjSum, mem_insert, mem_singleton] at hv
        rcases hv with h | h
        · exact c1.2.2 (Finset.mem_toRight.2 (h ▸ hvF))
        · exact c2.2.2 (Finset.mem_toRight.2 (h ▸ hvF)))
  let cen : Fin n → Finset (ZMod M) := fun l => {rep (xx (g l)), rep (A (g l).1 - xx (g l))}
  let Cen := (univ : Finset (Fin n)).biUnion cen
  let CG := (univ : Finset (Fin n)).image fun l => (g l).1
  have hCen : #Cen ≤ 6 * u := by
    refine (Finset.card_biUnion_le_card_mul _ _ 2 fun l _ => Finset.card_le_two).trans ?_
    simp; omega
  have hCG : #CG ≤ 3 * u := Finset.card_image_le.trans (by simp; omega)
  have hcenH : ∀ l, cen l ⊆ H \ Res := fun l => by
    have := hg l (mem_univ _)
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact this.2.1
    · rw [mem_singleton.1 hv]; exact this.2.2.1
  have hgne : ∀ l l', l ≠ l' → (g l).1 ≠ (g l').1 ∧ Disjoint (cen l) (cen l') := by
    intro l l' h
    have hd := hgd l (mem_univ _) l' (mem_univ _) h
    refine ⟨fun e => ?_, ?_⟩
    · exact notBoth hd (Sum.inl (g l).1) (by simp) (by simp [e])
    · rw [Finset.disjoint_left]
      intro v h1 h2
      exact notBoth hd (Sum.inr v) (Finset.inr_mem_disjSum.2 h1)
        (Finset.inr_mem_disjSum.2 h2)
  -- the positions
  let W : Finset (Fin m) × ZMod M × ZMod M × Finset (ZMod M) → Finset (ZMod M) := fun a =>
    insert a.2.1 (insert a.2.2.1 a.2.2.2)
  obtain ⟨P, hP, hPd⟩ := greedy E 10
    (fun e (a : Finset (Fin m) × ZMod M × ZMod M × Finset (ZMod M)) => #a.1 ≤ 2 ∧
      Disjoint a.1 CG ∧ #a.2.2.2 ≤ 6 ∧ W a ⊆ H \ (Res ∪ Cen) ∧ a.2.1 ≠ a.2.2.1 ∧
      a.2.1 ∉ a.2.2.2 ∧ a.2.2.1 ∉ a.2.2.2 ∧ Cov A B a.1 (W a) ∧
      Cov A B a.1 (insert (sl e.2) (insert (dl e.1) a.2.2.2)) ∧
      ∃ t, cells (A (g e.1).1) (B (g e.1).1) (xx (g e.1), t) =
        {rep (xx (g e.1)), rep (A (g e.1).1 - xx (g e.1)), a.2.1, a.2.2.1})
    (fun _ a => a.1.disjSum (W a))
    (fun e a ha => by
      rw [Finset.card_disjSum]
      have h1 : #(W a) ≤ #a.2.2.2 + 1 + 1 := (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      have := ha.1; have := ha.2.2.1; omega)
    (fun e he F hFc => by
      have hFc' : #F ≤ 1950 * u := by omega
      have hg' := hg e.1 (mem_univ _)
      obtain ⟨G, p, q, Q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
        V.position (g e.1).1 (g e.1).2 (hh (sl e.2)) (hh (dl e.1)) (Res ∪ Cen ∪ F.toRight)
          (CG ∪ F.toLeft) (mem_sdiff.1 hg'.2.1).1 (by rw [rs]; exact hResH (slRes _))
          (by rw [rd]; exact hResH (dlRes _))
          (by rw [rs]; exact mem_union_left _ (mem_union_left _ (slRes _)))
          (by rw [rd]; exact mem_union_left _ (mem_union_left _ (dlRes _)))
          (by rw [rs, rd]; exact sldl _ _)
          (fun h => hg'.1 (mem_image.2 ⟨e, he, h.symm⟩))
          (by
            have h1 : #(Res ∪ Cen ∪ F.toRight) ≤ 1963 * u := by
              have := Finset.card_union_le (Res ∪ Cen) F.toRight
              have := Finset.card_union_le Res Cen
              have := toR F; omega
            have h1' : (#(Res ∪ Cen ∪ F.toRight) : ℝ) ≤ 1963 * u := by exact_mod_cast h1
            linarith)
          (by
            have h1 : #(CG ∪ F.toLeft) ≤ 1953 * u := by
              have := Finset.card_union_le CG F.toLeft
              have := toL F; omega
            have h1' : (#(CG ∪ F.toLeft) : ℝ) ≤ 1953 * u := by exact_mod_cast h1
            linarith)
      rw [rs, rd] at h11
      have hsub : insert p (insert q Q) ⊆ H \ (Res ∪ Cen ∪ F.toRight) :=
        insert_subset h5 (insert_subset h6 h4)
      refine ⟨(G, p, q, Q), ⟨h1, ?_, h3, ?_, h7, h8, h9, h10, h11, h12⟩, ?_⟩
      · exact Finset.disjoint_of_subset_right subset_union_left h2
      · exact hsub.trans (Finset.sdiff_subset_sdiff subset_rfl subset_union_left)
      · rw [Finset.disjoint_left]
        rintro (v | v) hv hvF
        · rw [Finset.inl_mem_disjSum] at hv
          exact Finset.disjoint_left.1 h2 hv (mem_union_right _ (Finset.mem_toLeft.2 hvF))
        · rw [Finset.inr_mem_disjSum] at hv
          exact (mem_sdiff.1 (hsub hv)).2 (mem_union_right _ (Finset.mem_toRight.2 hvF)))
  have hPne : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → Disjoint (P e).1 (P e').1 ∧ Disjoint (W (P e)) (W (P e')) := by
    intro e he e' he' h
    have hd := hPd e he e' he' h
    refine ⟨?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro v h1 h2
    · exact notBoth hd (Sum.inl v) (Finset.inl_mem_disjSum.2 h1)
        (Finset.inl_mem_disjSum.2 h2)
    · exact notBoth hd (Sum.inr v) (Finset.inr_mem_disjSum.2 h1)
        (Finset.inr_mem_disjSum.2 h2)
  have hWout : ∀ e ∈ E, ∀ v ∈ W (P e), v ∈ H ∧ v ∉ Res ∧ ∀ l, v ∉ cen l := by
    intro e he v hv
    have := mem_sdiff.1 ((hP e he).2.2.2.1 hv)
    rw [mem_union, not_or] at this
    exact ⟨this.1, this.2.1, fun l h => this.2.2 (mem_biUnion.2 ⟨l, mem_univ _, h⟩)⟩
  let Y' := (univ : Finset (Fin y)).image fun a => sl (Sum.inr a)
  let D' := (univ : Finset (Fin n)).image dl
  refine ⟨CG ∪ E.biUnion fun e => (P e).1, Y' ∪ D' ∪ Cen ∪ E.biUnion fun e => W (P e), ?_, ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_biUnion_le_card_mul E (fun e => (P e).1) 2 fun e he => (hP e he).1
    omega
  · intro v hv
    simp only [mem_union, or_assoc] at hv
    rw [mem_sdiff]
    have hS' : ∀ v ∈ S, v ∈ H ∧ v ∉ X := hSX
    rcases hv with h | h | h | h
    · obtain ⟨a, _, rfl⟩ := mem_image.1 h; exact hS' _ (ψ (Sum.inl a)).2
    · obtain ⟨a, _, rfl⟩ := mem_image.1 h; exact hS' _ (dlS a)
    · obtain ⟨l, _, h⟩ := mem_biUnion.1 h
      have := mem_sdiff.1 (hcenH l h)
      exact ⟨this.1, fun h' => this.2 (mem_union_left _ h')⟩
    · obtain ⟨e, he, h⟩ := mem_biUnion.1 h
      have := hWout e he v h
      exact ⟨this.1, fun h' => this.2.1 (mem_union_left _ h')⟩
  · intro X' hX' hX'c
    let X0 : Finset (Fin u) := univ.filter fun a => (sX a : ZMod M) ∈ X'
    have hX0 : X0.image (fun a => sl (Sum.inl a)) = X' := by
      ext v
      simp only [X0, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hv
        refine ⟨sX.symm ⟨v, hX' hv⟩, ?_, ?_⟩ <;> simp [sl, hv]
    have hX0c : #X0 = u - 4 * b := by
      rw [← hX'c, ← hX0, Finset.card_image_of_injective _
        (show Function.Injective fun a => sl (Sum.inl a) from slinj.comp Sum.inl_injective)]
    obtain ⟨f, finj, fE, fX⟩ := hrob X0 (by omega)
    -- the slots chosen by the matching
    have himg : (univ : Finset (Fin n)).image (fun l => sl (f l)) = X' ∪ Y' := by
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨l, _, rfl⟩ := mem_image.1 hv
        rcases hfl : f l with a | a
        · refine mem_union_left _ ?_
          rw [← hX0]; exact mem_image_of_mem _ (fX l a hfl)
        · exact mem_union_right _ (mem_image_of_mem _ (mem_univ a))
      · rw [Finset.card_image_of_injective _
          (show Function.Injective fun l => sl (f l) from slinj.comp finj)]
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_image_of_injective _
          (show Function.Injective fun a => sl (Sum.inr a) from slinj.comp Sum.inr_injective)]
        simp; omega
    let Uc : Fin n → Finset (ZMod M) := fun l => {rep (xx (g l)), rep (A (g l).1 - xx (g l)),
      (P (l, f l)).2.1, (P (l, f l)).2.2.1}
    let Ue : Fin n × (Fin u ⊕ Fin y) → Finset (ZMod M) := fun e =>
      if e.2 = f e.1 then insert (sl e.2) (insert (dl e.1) (P e).2.2.2) else W (P e)
    have hUc : ∀ l v, v ∈ Uc l ↔ v ∈ cen l ∨ v = (P (l, f l)).2.1 ∨ v = (P (l, f l)).2.2.1 := by
      intro l v; simp only [Uc, cen, mem_insert, mem_singleton]; tauto
    have pW : ∀ e, (P e).2.1 ∈ W (P e) ∧ (P e).2.2.1 ∈ W (P e) ∧ ∀ v ∈ (P e).2.2.2, v ∈ W (P e) :=
      fun e => ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), fun v hv =>
        mem_insert_of_mem (mem_insert_of_mem hv)⟩
    have hUcW : ∀ l v, v ∈ Uc l → v ∈ cen l ∨ v ∈ W (P (l, f l)) := by
      intro l v hv
      rcases (hUc l v).1 hv with h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (pW _).1
      · exact Or.inr (pW _).2.1
    have hUe : ∀ e v, v ∈ Ue e → v ∈ W (P e) ∨ (e.2 = f e.1 ∧ (v = sl e.2 ∨ v = dl e.1)) := by
      intro e v hv
      simp only [Ue] at hv
      split_ifs at hv with h
      · rcases mem_insert.1 hv with rfl | hv
        · exact Or.inr ⟨h, Or.inl rfl⟩
        rcases mem_insert.1 hv with rfl | hv
        · exact Or.inr ⟨h, Or.inr rfl⟩
        · exact Or.inl ((pW e).2.2 v hv)
      · exact Or.inl hv
    have hcW : ∀ l v, v ∈ cen l → ∀ e ∈ E, v ∉ W (P e) := fun l v hv e he h =>
      (hWout e he v h).2.2 l hv
    have hcRes : ∀ l v, v ∈ cen l → v ∉ Res := fun l v hv => (mem_sdiff.1 (hcenH l hv)).2
    have cov1 : Cov A B CG ((univ : Finset (Fin n)).biUnion Uc) := by
      have h := Cov.biUnion (A := A) (B := B) (univ : Finset (Fin n)) (fun l => {(g l).1}) Uc
        (fun l _ => ?_) (fun l _ l' _ h => by simpa using (hgne l l' h).1) (fun l _ l' _ h => ?_)
      · rwa [Finset.biUnion_singleton] at h
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, t, ht⟩ := hP _ (fE l)
        have hc4 : #(Uc l) = 4 := by
          have e1 : ∀ v ∈ cen l, v ≠ (P (l, f l)).2.1 ∧ v ≠ (P (l, f l)).2.2.1 := fun v hv =>
            ⟨fun h => hcW l v hv _ (fE l) (h ▸ (pW _).1),
              fun h => hcW l v hv _ (fE l) (h ▸ (pW _).2.1)⟩
          have a1 := e1 _ (mem_insert_self _ _)
          have a2 := e1 _ (mem_insert_of_mem (mem_singleton_self _))
          have a3 := (hg l (mem_univ _)).2.2.2
          simp only [Uc]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using h5
          · simp only [mem_insert, mem_singleton, not_or]; exact a2
          · simp only [mem_insert, mem_singleton, not_or]; exact ⟨a3, a1⟩
        have := Cov.single (A := A) (B := B) (g l).1 (xx (g l), t) (by rw [ht]; exact hc4)
        rwa [ht] at this
      · rw [Finset.disjoint_left]
        intro v hv hv'
        have hne : ((l, f l) : Fin n × (Fin u ⊕ Fin y)) ≠ (l', f l') := fun e =>
          h (congrArg Prod.fst e)
        rcases hUcW l v hv with a | a <;> rcases hUcW l' v hv' with a' | a'
        · exact Finset.disjoint_left.1 (hgne l l' h).2 a a'
        · exact hcW l v a _ (fE l') a'
        · exact hcW l' v a' _ (fE l) a
        · exact Finset.disjoint_left.1 (hPne _ (fE l) _ (fE l') hne).2 a a'
    have cov2 : Cov A B (E.biUnion fun e => (P e).1) (E.biUnion Ue) := by
      refine Cov.biUnion E (fun e => (P e).1) Ue (fun e he => ?_)
        (fun e he e' he' h => (hPne e he e' he' h).1) (fun e he e' he' h => ?_)
      · simp only [Ue]
        split_ifs
        · exact (hP e he).2.2.2.2.2.2.2.2.1
        · exact (hP e he).2.2.2.2.2.2.2.1
      · rw [Finset.disjoint_left]
        intro v hv hv'
        have inRes : ∀ e : Fin n × (Fin u ⊕ Fin y), v = sl e.2 ∨ v = dl e.1 → v ∈ Res := by
          rintro e (rfl | rfl)
          · exact slRes _
          · exact dlRes _
        rcases hUe e v hv with a | ⟨a, c⟩ <;> rcases hUe e' v hv' with a' | ⟨a', c'⟩
        · exact Finset.disjoint_left.1 (hPne e he e' he' h).2 a a'
        · exact (hWout e he v a).2.1 (inRes _ c')
        · exact (hWout e' he' v a').2.1 (inRes _ c)
        · have hl : e.1 = e'.1 := by
            rcases c with c | c <;> rcases c' with c' | c' <;> rw [c] at c'
            · have := slinj c'; rw [a, a'] at this; exact finj this
            · exact absurd c' (sldl _ _)
            · exact absurd c'.symm (sldl _ _)
            · exact dlinj c'
          exact h (Prod.ext hl (by rw [a, a', hl]))
    have hG : Disjoint CG (E.biUnion fun e => (P e).1) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun e he => (hP e he).2.1.symm
    have hdis : Disjoint ((univ : Finset (Fin n)).biUnion Uc) (E.biUnion Ue) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨l, _, hv⟩ := mem_biUnion.1 hv
      obtain ⟨e, he, hv'⟩ := mem_biUnion.1 hv'
      have inRes : v = sl e.2 ∨ v = dl e.1 → v ∈ Res := by
        rintro (rfl | rfl)
        · exact slRes _
        · exact dlRes _
      rcases hUcW l v hv with a | a
      · rcases hUe e v hv' with a' | ⟨_, c⟩
        · exact hcW l v a e he a'
        · exact hcRes l v a (inRes c)
      · by_cases hel : e = (l, f l)
        · subst hel
          have h1 := (hUc l v).1 hv
          simp only [Ue, if_true] at hv'
          obtain ⟨_, _, _, _, _, h6, h7, _⟩ := hP _ (fE l)
          have hvR := (hWout _ (fE l) v a).2.1
          rcases mem_insert.1 hv' with b1 | b1
          · exact hvR (b1 ▸ slRes _)
          rcases mem_insert.1 b1 with b1 | b1
          · exact hvR (b1 ▸ dlRes _)
          rcases h1 with b2 | b2 | b2
          · exact hcW l v b2 _ (fE l) a
          · exact h6 (b2 ▸ b1)
          · exact h7 (b2 ▸ b1)
        · rcases hUe e v hv' with a' | ⟨_, c⟩
          · exact Finset.disjoint_left.1 (hPne _ he _ (fE l) hel).2 a' a
          · exact (hWout _ (fE l) v a).2.1 (inRes c)
    have h := cov1.union cov2 hG hdis
    convert h using 1
    ext v
    have hXY : v ∈ X' ∪ Y' ↔ ∃ l, sl (f l) = v := by rw [← himg]; simp
    constructor
    · intro hv
      have hv2 : v ∈ X' ∪ Y' ∨ v ∈ D' ∨ v ∈ Cen ∨ v ∈ E.biUnion fun e => W (P e) := by
        simp only [mem_union] at hv ⊢; tauto
      rw [mem_union]
      rcases hv2 with h1 | h1 | h1 | h1
      · obtain ⟨l, rfl⟩ := hXY.1 h1
        right
        exact mem_biUnion.2 ⟨_, fE l, by simp [Ue]⟩
      · obtain ⟨l, _, rfl⟩ := mem_image.1 h1
        right
        exact mem_biUnion.2 ⟨_, fE l, by simp [Ue]⟩
      · obtain ⟨l, _, h1⟩ := mem_biUnion.1 h1
        left
        exact mem_biUnion.2 ⟨l, mem_univ _, (hUc l v).2 (Or.inl h1)⟩
      · obtain ⟨e, he, h1⟩ := mem_biUnion.1 h1
        by_cases hel : e.2 = f e.1
        · have hee : (e.1, f e.1) = e := by rw [← hel]
          rcases mem_insert.1 h1 with h2 | h2
          · left
            exact mem_biUnion.2 ⟨e.1, mem_univ _, (hUc _ v).2 (Or.inr (Or.inl (by rw [hee]; exact h2)))⟩
          rcases mem_insert.1 h2 with h2 | h2
          · left
            exact mem_biUnion.2 ⟨e.1, mem_univ _, (hUc _ v).2 (Or.inr (Or.inr (by rw [hee]; exact h2)))⟩
          · right
            refine mem_biUnion.2 ⟨e, he, ?_⟩
            simp only [Ue, hel, if_true]
            exact mem_insert_of_mem (mem_insert_of_mem h2)
        · right
          refine mem_biUnion.2 ⟨e, he, ?_⟩
          simp only [Ue, hel, if_false]
          exact h1
    · intro hv
      have goal : v ∈ X' ∪ Y' ∨ v ∈ D' ∨ v ∈ Cen ∨ v ∈ E.biUnion fun e => W (P e) := by
        rcases mem_union.1 hv with h1 | h1
        · obtain ⟨l, _, h1⟩ := mem_biUnion.1 h1
          rcases hUcW l v h1 with h2 | h2
          · exact Or.inr (Or.inr (Or.inl (mem_biUnion.2 ⟨l, mem_univ _, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (mem_biUnion.2 ⟨_, fE l, h2⟩)))
        · obtain ⟨e, he, h1⟩ := mem_biUnion.1 h1
          rcases hUe e v h1 with h2 | ⟨h2, h3 | h3⟩
          · exact Or.inr (Or.inr (Or.inr (mem_biUnion.2 ⟨e, he, h2⟩)))
          · exact Or.inl (hXY.2 ⟨e.1, by rw [h3, h2]⟩)
          · exact Or.inr (Or.inl (mem_image.2 ⟨e.1, mem_univ _, h3.symm⟩))
      simp only [mem_union] at goal ⊢; tauto

end CubeTiling
