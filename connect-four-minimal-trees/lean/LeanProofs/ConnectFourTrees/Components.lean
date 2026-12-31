import LeanProofs.ConnectFourTrees.AdjacentMarks
import LeanProofs.ConnectFourTrees.Pairing

/-!
# Components of a board

Report, "Game facts" and "Choosing a W move". Maker-Breaker wins persist when targets are added
and when the board is enlarged; a Breaker stone at `r` splits a tree board into the sides at `r`,
and if every side loses then the board loses (`split`, an instance of `defence` with no pairs).
A minimal connected winning sub-board exists by finiteness, and a winning move played there gives
the component rule: after any reply, the component of the move still wins (`comp_rule`).
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

section Abstract

variable {H H' : Finset (Finset V)} {A B : Finset V}

lemma Complete.mono_H (h : Complete H A) (hH : H ⊆ H') : Complete H' A :=
  let ⟨t, ht, htA⟩ := h; ⟨t, hH ht, htA⟩

/-- More targets help Maker. -/
theorem MB.mono_H (h : MB H A B) (hH : H ⊆ H') : MB H' A B := by
  induction h with
  | won hc => exact .won (hc.mono_H hH)
  | win1 x hxA hxB hc => exact .win1 x hxA hxB (hc.mono_H hH)
  | move x hxA hxB hex _ ih => exact .move x hxA hxB hex ih

lemma Quick.mono_H (h : Quick H A B) (hH : H ⊆ H') : Quick H' A B := by
  rcases h with hc | ⟨x, h1, h2, hc⟩ | ⟨x, p, q, h1, h2, h3, h4, h5, h6, h7, hc1, hc2⟩
  · exact .inl (hc.mono_H hH)
  · exact .inr (.inl ⟨x, h1, h2, hc.mono_H hH⟩)
  · exact .inr (.inr ⟨x, p, q, h1, h2, h3, h4, h5, h6, h7, hc1.mono_H hH, hc2.mono_H hH⟩)

lemma Quick.mono_B {B' : Finset V} (h : Quick H A B) (hB : B' ⊆ B) : Quick H A B' := by
  rcases h with hc | ⟨x, h1, h2, hc⟩ | ⟨x, p, q, h1, h2, h3, h4, h5, h6, h7, hc1, hc2⟩
  · exact .inl hc
  · exact .inr (.inl ⟨x, h1, fun h => h2 (hB h), hc⟩)
  · exact .inr (.inr ⟨x, p, q, h1, fun h => h2 (hB h), h3, fun h => h4 (hB h), h5,
      fun h => h6 (hB h), h7, hc1, hc2⟩)

/-- The three shapes of a Maker win. -/
lemma MB.cases' (h : MB H A B) : Complete H A ∨ (∃ x, x ∉ A ∧ x ∉ B ∧ Complete H (insert x A)) ∨
    ∃ x, x ∉ A ∧ x ∉ B ∧ (∃ y, y ∉ insert x A ∧ y ∉ B) ∧
      ∀ y, y ∉ insert x A → y ∉ B → MB H (insert x A) (insert y B) := by
  cases h with
  | won hc => exact .inl hc
  | win1 x h1 h2 hc => exact .inr (.inl ⟨x, h1, h2, hc⟩)
  | move x h1 h2 hex hall => exact .inr (.inr ⟨x, h1, h2, hex, hall⟩)

/-- Maker only ever needs targets free of Breaker's present cells. -/
theorem MB.filter_dead (h : MB H A B) {B0 : Finset V} :
    Disjoint A B → B0 ⊆ B → MB (H.filter fun t => Disjoint t B0) A B := by
  induction h with
  | won hc =>
    intro hd hB0
    obtain ⟨t, ht, htA⟩ := hc
    exact .won ⟨t, mem_filter.2 ⟨ht, disjoint_of_subset_left htA
      (disjoint_of_subset_right hB0 hd)⟩, htA⟩
  | win1 x hxA hxB hc =>
    intro hd hB0
    obtain ⟨t, ht, htA⟩ := hc
    refine .win1 x hxA hxB ⟨t, mem_filter.2 ⟨ht, disjoint_of_subset_left htA ?_⟩, htA⟩
    rw [disjoint_insert_left]
    exact ⟨fun h => hxB (hB0 h), disjoint_of_subset_right hB0 hd⟩
  | move x hxA hxB hex _ ih =>
    intro hd hB0
    exact .move x hxA hxB hex fun y hy1 hy2 =>
      ih y hy1 hy2 (disj_step hd hxB hy1) (hB0.trans (subset_insert _ _))

end Abstract

variable {G : SimpleGraph V}

/-- A win on a sub-board persists on a larger board with more marks. -/
theorem MB.enlarge {S U M M' : Finset V} (h : MB (res (P4 G) S) M (univ \ S)) (hMS : M ⊆ S)
    (hSU : S ⊆ U) (hM : M ⊆ M') (hM'U : M' ⊆ U) : MB (res (P4 G) U) M' (univ \ U) := by
  have h1 : res (P4 G) S ⊆ res (P4 G) U := fun t ht =>
    mem_res.2 ⟨(mem_res.1 ht).1, (mem_res.1 ht).2.trans hSU⟩
  refine (h.mono_H h1).mono ?_ M' (univ \ U) ?_ hM ?_
  · exact disjoint_left.2 fun v hv hv' => (mem_sdiff.1 hv').2 (hMS hv)
  · exact disjoint_left.2 fun v hv hv' => (mem_sdiff.1 hv').2 (hM'U hv)
  · intro v hv; simp only [mem_sdiff, mem_univ, true_and] at hv ⊢; exact fun h => hv (hSU h)

lemma side_nbr_disj (hG : G.IsTree) {r c c' : V} (hc : G.Adj r c) (hc' : G.Adj r c')
    (hne : c ≠ c') : Disjoint (side G r c) (side G r c') :=
  disjoint_of_subset_left (side_nest hG.isAcyclic hc'.symm hc hne)
    (side_disjoint hG.isAcyclic hc'.symm)

/-- A target avoiding `r` lies in one side at `r`. -/
lemma P4_in_side (hG : G.IsTree) {t : Finset V} (ht : t ∈ P4 G) {r : V} (hr : r ∉ t) {v : V}
    (hv : v ∈ t) : ∃ c, G.Adj r c ∧ v ∈ side G r c ∧ t ⊆ side G r c := by
  have hvr : v ≠ r := fun h => hr (h ▸ hv)
  obtain ⟨c, hrc, hvc⟩ := exists_toward hG hvr
  refine ⟨c, hrc, hvc, fun w hw => ?_⟩
  by_contra hwc
  have hw' : w ∈ side G c r := (side_iff_not hG hrc.symm w).2 hwc
  exact hr (P4_cross hG hrc ht hv hw hvc hw').1

/-- A connected board avoiding `r` lies in one side at `r`. -/
lemma Conn.in_side (hG : G.IsTree) {S : Finset V} (hS : Conn G S) {r w : V} (hr : r ∉ S)
    (hw : w ∈ S) : ∃ c, G.Adj r c ∧ S ⊆ side G r c := by
  have hwr : w ≠ r := fun h => hr (h ▸ hw)
  obtain ⟨c, hrc, hwc⟩ := exists_toward hG hwr
  refine ⟨c, hrc, fun v hv => ?_⟩
  by_contra hvc
  exact hr (hS r c hrc ⟨w, hw, hwc⟩ ⟨v, hv, (side_iff_not hG hrc.symm v).2 hvc⟩).1

/-- **Splitting at a Breaker cell.** If Maker wins a tree board in which Breaker holds `r`, some
side at `r` wins on its own, with the marks it contains and no Breaker cell inside. -/
theorem split (hG : G.IsTree) {S M B : Finset V} (hS : Conn G S) {r : V} (hrS : r ∈ S)
    (hrB : r ∈ B) (hMS : M ⊆ S) (hd : Disjoint M B) (hW : MB (res (P4 G) S) M B) :
    ∃ c ∈ S, G.Adj r c ∧
      MB (res (P4 G) (S ∩ side G r c)) (M ∩ side G r c) (univ \ (S ∩ side G r c)) := by
  classical
  by_contra hcon
  push Not at hcon
  have hW' := hW.filter_dead (B0 := {r}) hd (by simpa using hrB)
  let I : Finset V := S.filter (G.Adj r ·)
  let X : V → Finset V := fun c => S ∩ side G r c
  have hD : DefHyp ((res (P4 G) S).filter fun t => Disjoint t {r}) I X (fun _ => ∅) ∅ id M :=
    { hm := by simp
      hEQ := by simp
      hEX := by simp
      hXQ := by simp
      hov := by
        intro i hi j hj hij v hv
        exfalso
        simp only [I, mem_filter] at hi hj
        simp only [X, mem_inter] at hv
        exact disjoint_left.1 (side_nbr_disj hG hi.2 hj.2 hij) hv.1.2 hv.2.2
      ht := by
        intro t ht
        right
        obtain ⟨ht1, htr⟩ := mem_filter.1 ht
        obtain ⟨htP, htS⟩ := mem_res.1 ht1
        have hr : r ∉ t := fun h => disjoint_left.1 htr h (mem_singleton_self r)
        obtain ⟨v, hv⟩ : t.Nonempty := by
          rw [← card_pos, P4_card htP]; omega
        obtain ⟨c, hrc, hvc, hsub⟩ := P4_in_side hG htP hr hv
        have hcS : c ∈ S := hS.toward_mem hG hrS (htS hv) hrc hvc
        exact ⟨c, by simp [I, hcS, hrc], subset_inter htS hsub⟩ }
  refine defence hD (A := M) (B := B) ⟨subset_rfl, hd, by simp, fun c hc => ?_⟩ hW'
  simp only [I, mem_filter] at hc
  intro h
  apply hcon c hc.1 hc.2
  have hsub : res ((res (P4 G) S).filter fun t => Disjoint t {r}) (X c) ⊆
      res (P4 G) (S ∩ side G r c) := by
    intro t ht
    simp only [mem_res, mem_filter] at ht
    exact mem_res.2 ⟨ht.1.1.1, ht.2⟩
  refine (h.mono_H hsub).mono (regDisj (empty_subset _) hd) _ _ ?_ ?_ ?_
  · exact disjoint_left.2 fun v hv hv' => by
      simp only [mem_inter, mem_sdiff, mem_univ, true_and] at hv hv'
      exact hv' ⟨hMS hv.1, hv.2⟩
  · intro v hv
    simp only [X, mem_union, mem_inter, notMem_empty, false_or] at hv
    exact mem_inter.2 ⟨hv.1, hv.2.2⟩
  · intro v hv
    exact mem_union_right _ hv

/-- A minimal connected winning sub-board, with inherited marks. -/
theorem exists_min_sub {U M : Finset V} (hU : Conn G U)
    (hW : MB (res (P4 G) U) (M ∩ U) (univ \ U)) :
    ∃ S ⊆ U, Conn G S ∧ MB (res (P4 G) S) (M ∩ S) (univ \ S) ∧
      ∀ S' ⊆ S, S' ≠ S → Conn G S' → ¬ MB (res (P4 G) S') (M ∩ S') (univ \ S') := by
  classical
  let F := U.powerset.filter fun S => Conn G S ∧ MB (res (P4 G) S) (M ∩ S) (univ \ S)
  have hF : F.Nonempty := ⟨U, by simp [F, hU, hW]⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image F card hF
  simp only [F, mem_filter, mem_powerset] at hS hmin
  refine ⟨S, hS.1, hS.2.1, hS.2.2, fun S' hS' hne hc hw => ?_⟩
  have := hmin S' ⟨hS'.trans hS.1, hc, hw⟩
  have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS', hne⟩)
  omega

/-- **The component rule.** In a connected winning position with no completed target there is a
move `w` that completes a target, or that wins and after which every reply `r` in the board
leaves the side of `r` containing `w` winning. -/
theorem comp_rule (hG : G.IsTree) {U A : Finset V} (hU : Conn G U) (hAU : A ⊆ U)
    (hW : MB (res (P4 G) U) A (univ \ U)) (hnc : ¬ Complete (res (P4 G) U) A) :
    ∃ w ∈ U, w ∉ A ∧ (Complete (res (P4 G) U) (insert w A) ∨
      (MB (res (P4 G) U) (insert w A) (univ \ U) ∧
        ∀ r ∈ U, r ≠ w → r ∉ A → ∃ c ∈ U, G.Adj r c ∧ w ∈ side G r c ∧
          MB (res (P4 G) (U ∩ side G r c)) (insert w A ∩ side G r c)
            (univ \ (U ∩ side G r c)))) := by
  classical
  rw [← inter_eq_left.2 hAU] at hW
  obtain ⟨S, hSU, hS, hWS, hmin⟩ := exists_min_sub hU hW
  have hresS : res (P4 G) S ⊆ res (P4 G) U := fun t ht =>
    mem_res.2 ⟨(mem_res.1 ht).1, (mem_res.1 ht).2.trans hSU⟩
  rcases hWS.cases' with hc | ⟨w, hw1, hw2, hc⟩ | ⟨w, hw1, hw2, hex, hall⟩
  · exact absurd ((hc.mono_H hresS).mono inter_subset_left) hnc
  · have hwS : w ∈ S := by simpa using hw2
    refine ⟨w, hSU hwS, fun h => hw1 (mem_inter.2 ⟨h, hwS⟩), .inl ?_⟩
    exact (hc.mono_H hresS).mono (insert_subset_insert _ inter_subset_left)
  have hwS : w ∈ S := by simpa using hw2
  have hwA : w ∉ A := fun h => hw1 (mem_inter.2 ⟨h, hwS⟩)
  have hMS : insert w (A ∩ S) ⊆ S := insert_subset hwS inter_subset_right
  have hwU : insert w A ⊆ U := insert_subset (hSU hwS) hAU
  -- the move wins on `S` against no reply
  have hpass : MB (res (P4 G) S) (insert w (A ∩ S)) (univ \ S) := by
    obtain ⟨y, hy1, hy2⟩ := hex
    refine (hall y hy1 hy2).mono ?_ _ _ ?_ subset_rfl (subset_insert _ _)
    · exact disj_step (disjoint_left.2 fun v hv hv' => (mem_sdiff.1 hv').2 (mem_inter.1 hv).2)
        hw2 hy1
    · exact disjoint_left.2 fun v hv hv' => (mem_sdiff.1 hv').2 (hMS hv)
  refine ⟨w, hSU hwS, hwA, .inr ⟨hpass.enlarge hMS hSU
    (insert_subset_insert _ inter_subset_left) hwU, fun r hrU hrw hrA => ?_⟩⟩
  by_cases hrS : r ∈ S
  · have hr1 : r ∉ insert w (A ∩ S) := by
      simp only [mem_insert, mem_inter, not_or]; exact ⟨hrw, fun h => hrA h.1⟩
    have hr2 : r ∉ univ \ S := by simpa using hrS
    obtain ⟨c, hcS, hrc, hWc⟩ := split hG hS hrS (mem_insert_self _ _) hMS
      (disj_step (disjoint_left.2 fun v hv hv' => (mem_sdiff.1 hv').2 (mem_inter.1 hv).2) hw2 hr1)
      (hall r hr1 hr2)
    by_cases hwc : w ∈ side G r c
    · refine ⟨c, hSU hcS, hrc, hwc, hWc.enlarge (inter_subset_inter_right hMS) ?_ ?_ ?_⟩
      · exact inter_subset_inter_right hSU
      · exact inter_subset_inter_right (insert_subset_insert _ inter_subset_left)
      · exact inter_subset_inter_right hwU
    · exfalso
      refine hmin (S ∩ side G r c) inter_subset_left ?_ (hS.inter (conn_side hG hrc)) ?_
      · intro h
        have : r ∈ S ∩ side G r c := by rw [h]; exact hrS
        exact not_mem_side hG.isAcyclic hrc (mem_inter.1 this).2
      · refine hWc.mono ?_ _ _ ?_ ?_ subset_rfl
        · exact disjoint_left.2 fun v hv hv' => by
            simp only [mem_inter, mem_insert, mem_sdiff, mem_univ, true_and] at hv hv'
            rcases hv.1 with rfl | h
            · exact hv' ⟨hwS, hv.2⟩
            · exact hv' ⟨h.2, hv.2⟩
        · exact disjoint_left.2 fun v hv hv' => by
            simp only [mem_inter, mem_sdiff, mem_univ, true_and] at hv hv'
            exact hv' hv.2
        · intro v hv
          simp only [mem_inter, mem_insert] at hv ⊢
          rcases hv.1 with rfl | h
          · exact absurd hv.2 hwc
          · exact ⟨h.1, h.2, hv.2⟩
  · obtain ⟨c, hrc, hSc⟩ := hS.in_side hG hrS hwS
    refine ⟨c, hU.toward_mem hG hrU (hSU hwS) hrc (hSc hwS), hrc, hSc hwS,
      hpass.enlarge hMS (subset_inter hSU hSc) ?_ (inter_subset_inter_right hwU)⟩
    exact subset_inter (insert_subset_insert _ inter_subset_left) (hMS.trans hSc)

lemma res_res_inter {H : Finset (Finset V)} {U X : Finset V} :
    res (res H U) X = res H (U ∩ X) := by
  ext t; simp only [mem_res, subset_inter_iff]; tauto

/-- **Pairing on a board.** If Maker wins on `U`, and `U` is covered by `X` and `Y` meeting only
in marks, with every target in `X`, in `Y`, or through both free cells `u ∈ X` and `w ∈ Y`, then
`X` wins with `u` marked or `Y` wins with `w` marked. -/
theorem pair_boards {U A X Y : Finset V} {u w : V} (hAU : A ⊆ U)
    (hW : MB (res (P4 G) U) A (univ \ U)) (hXU : X ⊆ U) (hYU : Y ⊆ U) (hcov : U ⊆ X ∪ Y)
    (hXY : X ∩ Y ⊆ A) (ht : ∀ t ∈ P4 G, t ⊆ U → t ⊆ X ∨ t ⊆ Y ∨ (u ∈ t ∧ w ∈ t))
    (hu : u ∈ X) (hw : w ∈ Y) (huA : u ∉ A) (hwA : w ∉ A) :
    MB (res (P4 G) X) (insert u (A ∩ X)) (univ \ X) ∨
      MB (res (P4 G) Y) (insert w (A ∩ Y)) (univ \ Y) := by
  classical
  by_contra hcon
  push Not at hcon
  have hp : PairHyp (res (P4 G) U) (X ∪ (univ \ U)) Y u w :=
    { hu := mem_union_left _ hu
      hw := hw
      hcov := fun v => by
        by_cases hv : v ∈ U
        · rcases mem_union.1 (hcov hv) with h | h
          · exact .inl (mem_union_left _ h)
          · exact .inr h
        · exact .inl (mem_union_right _ (by simpa using hv))
      ht := fun t ht' => by
        obtain ⟨htP, htU⟩ := mem_res.1 ht'
        rcases ht t htP htU with h | h | h
        · exact .inl (h.trans subset_union_left)
        · exact .inr (.inl h)
        · exact .inr (.inr h) }
  refine pairing hp ⟨disjoint_left.2 fun v hv hv' => (mem_sdiff.1 hv').2 (hAU hv), ?_, ?_, ?_,
    fun h => absurd h huA, fun h => absurd h hwA⟩ hW
  · intro v hvX hvY
    rcases mem_union.1 hvX with h | h
    · exact hXY (mem_inter.2 ⟨h, hvY⟩)
    · exact absurd (hYU hvY) (by simpa using h)
  · have e1 : res (res (P4 G) U) (X ∪ (univ \ U)) = res (P4 G) X := by
      rw [res_res_inter]; congr 1; ext v; simp only [mem_inter, mem_union, mem_sdiff, mem_univ,
        true_and]; constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact h2
        · exact absurd h1 h2
      · intro h; exact ⟨hXU h, .inl h⟩
    have e2 : A ∩ (X ∪ (univ \ U)) = A ∩ X := by
      ext v; simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd (hAU h1) h2
      · rintro ⟨h1, h2⟩; exact ⟨h1, .inl h2⟩
    have e3 : (univ \ U).erase u ∪ (univ \ (X ∪ (univ \ U))) = univ \ X := by
      ext v; simp only [mem_union, mem_erase, mem_sdiff, mem_univ, true_and, not_or, not_not]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact fun hv => h (hXU hv)
        · exact h
      · intro h
        by_cases hv : v ∈ U
        · exact .inr ⟨h, hv⟩
        · exact .inl ⟨fun e => hv (e ▸ hXU hu), hv⟩
    rw [e1, e2, e3]; exact hcon.1
  · have e1 : res (res (P4 G) U) Y = res (P4 G) Y := by
      rw [res_res_inter, inter_eq_right.2 hYU]
    have e3 : (univ \ U).erase w ∪ (univ \ Y) = univ \ Y := by
      ext v; simp only [mem_union, mem_erase, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | h)
        · exact fun hv => h (hYU hv)
        · exact h
      · exact .inr
    rw [e1, e3]; exact hcon.2

/-- **Edge pairing.** For a free edge `uw` of a winning board, the `u` side wins with `u` marked
or the `w` side wins with `w` marked. -/
theorem edge_pairing (hG : G.IsTree) {U A : Finset V} (hAU : A ⊆ U)
    (hW : MB (res (P4 G) U) A (univ \ U)) {u w : V} (huU : u ∈ U) (hwU : w ∈ U) (huA : u ∉ A)
    (hwA : w ∉ A) (huw : G.Adj u w) :
    MB (res (P4 G) (U ∩ side G w u)) (insert u (A ∩ side G w u)) (univ \ (U ∩ side G w u)) ∨
      MB (res (P4 G) (U ∩ side G u w)) (insert w (A ∩ side G u w))
        (univ \ (U ∩ side G u w)) := by
  have hA : ∀ s : Finset V, A ∩ (U ∩ s) = A ∩ s := fun s => by
    rw [← inter_assoc, inter_eq_left.2 hAU]
  have := pair_boards (X := U ∩ side G w u) (Y := U ∩ side G u w) (u := u) (w := w) hAU hW inter_subset_left inter_subset_left ?_ ?_ ?_
    (mem_inter.2 ⟨huU, self_mem_side w u⟩) (mem_inter.2 ⟨hwU, self_mem_side u w⟩) huA hwA
  · rwa [hA, hA] at this
  · intro v hv
    rcases side_cover hG.connected huw.symm v with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨hv, h⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hv, h⟩)
  · intro v hv
    simp only [mem_inter] at hv
    exact absurd hv.2.2 (disjoint_left.1 (side_disjoint hG.isAcyclic huw.symm) hv.1.2)
  · intro t ht htU
    by_cases h1 : t ⊆ U ∩ side G w u
    · exact .inl h1
    by_cases h2 : t ⊆ U ∩ side G u w
    · exact .inr (.inl h2)
    obtain ⟨y, hy, hy'⟩ := not_subset.1 h1
    obtain ⟨v, hv, hv'⟩ := not_subset.1 h2
    have hyY : y ∈ side G u w := (side_cover hG.connected huw.symm y).resolve_left
      (fun h => hy' (mem_inter.2 ⟨htU hy, h⟩))
    have hvX : v ∈ side G w u := (side_cover hG.connected huw.symm v).resolve_right
      (fun h => hv' (mem_inter.2 ⟨htU hv, h⟩))
    obtain ⟨h3, h4⟩ := P4_cross hG huw.symm ht hv hy hvX hyY
    exact .inr (.inr ⟨h4, h3⟩)

/-- **Pairing through a degree-two mark.** A mark `a` whose only board neighbours are the free
`x` and `d`: the `x` side (with `a`) wins with `x` marked, or the `d` side (with `a`) wins with
`d` marked. -/
theorem mark_pairing (hG : G.IsTree) {U A : Finset V} (hU : Conn G U) (hAU : A ⊆ U)
    (hW : MB (res (P4 G) U) A (univ \ U)) {a x d : V} (ha : a ∈ A) (hxU : x ∈ U) (hdU : d ∈ U)
    (hxA : x ∉ A) (hdA : d ∉ A) (hax : G.Adj a x) (had : G.Adj a d) (hxd : x ≠ d)
    (hdeg : ∀ v ∈ U, G.Adj a v → v = x ∨ v = d) :
    MB (res (P4 G) (U ∩ side G d a)) (insert x (A ∩ side G d a)) (univ \ (U ∩ side G d a)) ∨
      MB (res (P4 G) (U ∩ side G x a)) (insert d (A ∩ side G x a))
        (univ \ (U ∩ side G x a)) := by
  have hA : ∀ s : Finset V, A ∩ (U ∩ s) = A ∩ s := fun s => by
    rw [← inter_assoc, inter_eq_left.2 hAU]
  have hxs : side G a x ⊆ side G d a := side_nest hG.isAcyclic had.symm hax hxd
  have hds : side G a d ⊆ side G x a := side_nest hG.isAcyclic hax.symm had hxd.symm
  have := pair_boards (X := U ∩ side G d a) (Y := U ∩ side G x a) (u := x) (w := d) hAU hW
    inter_subset_left inter_subset_left ?_ ?_ ?_
    (mem_inter.2 ⟨hxU, hxs (self_mem_side a x)⟩) (mem_inter.2 ⟨hdU, hds (self_mem_side a d)⟩)
    hxA hdA
  · rwa [hA, hA] at this
  · intro v hv
    rcases side_cover hG.connected had.symm v with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨hv, h⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hv, hds h⟩)
  · intro v hv
    simp only [mem_inter] at hv
    by_cases hva : v = a
    · exact hva ▸ ha
    exfalso
    obtain ⟨p, hap, hvp⟩ := exists_toward hG hva
    have hpU := hU.toward_mem hG (hAU ha) hv.1.1 hap hvp
    rcases hdeg p hpU hap with rfl | rfl
    · exact disjoint_left.1 (side_disjoint hG.isAcyclic hap) hvp hv.2.2
    · exact disjoint_left.1 (side_disjoint hG.isAcyclic hap) hvp hv.1.2
  · intro t ht htU
    by_cases h1 : t ⊆ U ∩ side G d a
    · exact .inl h1
    by_cases h2 : t ⊆ U ∩ side G x a
    · exact .inr (.inl h2)
    obtain ⟨y, hy, hy'⟩ := not_subset.1 h1
    obtain ⟨v, hv, hv'⟩ := not_subset.1 h2
    have hyd : y ∈ side G a d := (side_cover hG.connected had.symm y).resolve_left
      (fun h => hy' (mem_inter.2 ⟨htU hy, h⟩))
    have hvx : v ∈ side G a x := (side_cover hG.connected hax.symm v).resolve_left
      (fun h => hv' (mem_inter.2 ⟨htU hv, h⟩))
    have h3 := P4_cross hG had ht hy hv hyd (hxs hvx)
    have h4 := P4_cross hG hax ht hv hy hvx (hds hyd)
    exact .inr (.inr ⟨h4.2, h3.2⟩)

end ConnectFourTrees
