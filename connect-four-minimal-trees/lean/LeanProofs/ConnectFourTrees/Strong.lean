import LeanProofs.ConnectFourTrees.Components

/-!
# Strong-game steps on tree boards

The induction statement of the report: a connected marked board none of whose proper connected
sub-boards wins W from scratch (`Min`), and which wins W with its marks, wins S with its marks.
`Good G U` is that conclusion for `U`. This file has the local defence specialised to a tree
board with one Bob cell (`ld_tree`), the test that turns a failed bonus into a lost Bob attack
(`bob_lose`), quick positions with at most two Bob cells (`quick_sw`), and the case of two
adjacent marks (`adj_case`).
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- No proper connected sub-board wins W from scratch. -/
def Min (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ S ⊆ U, S ≠ U → Conn G S → ¬ MB (res (P4 G) S) ∅ (univ \ S)

/-- W with the marks implies S with the marks. -/
def Good (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ A ⊆ U, MB (res (P4 G) U) A (univ \ U) → SW (res (P4 G) U) A (univ \ U)

lemma Min.sub {U S : Finset V} (h : Min G U) (hS : S ⊆ U) : Min G S :=
  fun S' hS' hne hc => h S' (hS'.trans hS) (fun e => by
    subst e; exact hne (Subset.antisymm hS' hS)) hc

/-- Every vertex of a target has a neighbour in it. -/
lemma P4_nbr {t : Finset V} (ht : t ∈ P4 G) {v : V} (hv : v ∈ t) : ∃ w ∈ t, G.Adj v w := by
  obtain ⟨a, b, c, d, h1, h2, h3, -, -, -, rfl⟩ := mem_P4.1 ht
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨b, by simp, h1⟩
  · exact ⟨a, by simp, h1.symm⟩
  · exact ⟨d, by simp, h3⟩
  · exact ⟨c, by simp, h3.symm⟩

lemma res_P4' {U : Finset V} : ∀ t ∈ res (P4 G) U, t ⊆ U ∧ 4 ≤ t.card := fun _ ht => res_P4 ht

/-- A quick position wins when Bob has at most two cells on the board. -/
theorem quick_sw {U A B : Finset V} (h : Quick (res (P4 G) U) A B) (hB : (B ∩ U).card ≤ 2) :
    SW (res (P4 G) U) A B :=
  h.sw (bob_small res_P4' hB)

lemma card_bob {U : Finset V} (ys : Finset V) (hys : ys.card ≤ 2) :
    ((ys ∪ (univ \ U)) ∩ U).card ≤ 2 := by
  refine (card_le_card fun v hv => ?_).trans hys
  simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and] at hv
  rcases hv.1 with h | h
  · exact h
  · exact absurd hv.2 h

/-- **Local defence on a tree board** with one Bob cell `y`. -/
theorem ld_tree {U P O A0 : Finset V} {y : V} (hPU : P ⊆ U) (hOU : O ⊆ U) (hPO : Disjoint P O)
    (hyP : y ∉ P) (hyA : y ∉ A0) (hA0U : A0 ⊆ U)
    (hcov : ∀ v ∈ U, v ∉ A0 → v ≠ y → v ∈ P ∨ v ∈ O)
    (hsep : ∀ t ∈ P4 G, t ⊆ U → Disjoint t A0 → t ⊆ P ∨ t ⊆ O)
    (hmain : SW (res (P4 G) P) (A0 ∩ P) (univ \ P))
    (hout : ¬ MB (res (P4 G) O) ({y} ∩ O) (A0 ∪ (univ \ O))) :
    SW (res (P4 G) U) A0 (insert y (univ \ U)) := by
  have hy : LDHyp (res (P4 G) U) A0 (insert y (univ \ U)) P O :=
    { hPO := hPO
      hcov := fun v hvA hvB => by
        simp only [mem_insert, mem_sdiff, mem_univ, true_and, not_or, not_not] at hvB
        exact hcov v hvB.2 hvA hvB.1
      hsep := fun t ht hd => hsep t (mem_res.1 ht).1 (mem_res.1 ht).2 hd }
  refine local_defence hy A0 _ subset_rfl subset_rfl ?_ ?_ ?_
  · rw [disjoint_insert_right]
    exact ⟨hyA, disjoint_left.2 fun v hv hv' => (mem_sdiff.1 hv').2 (hA0U hv)⟩
  · have e1 : res (res (P4 G) U) P = res (P4 G) P := by rw [res_res_inter, inter_eq_right.2 hPU]
    have e2 : insert y (univ \ U) ∪ (univ \ P) = univ \ P := by
      ext v; simp only [mem_union, mem_insert, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ((rfl | h) | h)
        · exact hyP
        · exact fun hv => h (hPU hv)
        · exact h
      · exact .inr
    rw [e1, e2]; exact hmain
  · have e1 : res (res (P4 G) U) O = res (P4 G) O := by rw [res_res_inter, inter_eq_right.2 hOU]
    have e2 : insert y (univ \ U) ∩ O = {y} ∩ O := by
      ext v; simp only [mem_inter, mem_insert, mem_singleton, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact ⟨rfl, h'⟩
        · exact absurd (hOU h') h
      · rintro ⟨rfl, h'⟩; exact ⟨.inl rfl, h'⟩
    rw [e1, e2]; exact hout

/-- A failed test on a board `Z ⊇ O` with Bob's cell among the marks is a lost Bob attack on `O`. -/
lemma bob_lose {O Z M A0 : Finset V} {y : V} (hyA : y ∉ A0) (hOZ : O ⊆ Z) (hyM : {y} ∩ O ⊆ M) (hMZ : M ⊆ Z)
    (hnl : ¬ MB (res (P4 G) Z) M (univ \ Z)) :
    ¬ MB (res (P4 G) O) ({y} ∩ O) (A0 ∪ (univ \ O)) := by
  intro h
  have h1 : MB (res (P4 G) O) ({y} ∩ O) (univ \ O) :=
    h.mono (disjoint_left.2 fun v hv hv' => by
      simp only [mem_inter, mem_singleton, mem_union, mem_sdiff, mem_univ, true_and] at hv hv'
      rcases hv' with h | h
      · exact hyA (hv.1 ▸ h)
      · exact h hv.2) _ _ (disjoint_left.2 fun v hv hv' => (mem_sdiff.1 hv').2 (mem_inter.1 hv).2)
      subset_rfl subset_union_right
  exact hnl (h1.enlarge inter_subset_right hOZ hyM hMZ)

lemma disj_inter {U X Y : Finset V} (h : Disjoint X Y) : Disjoint (U ∩ X) (U ∩ Y) :=
  disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right h)

lemma ins_inter {U A s : Finset V} {g : V} (hAU : A ⊆ U) (hgU : g ∈ U) (hgs : g ∈ s) :
    insert g A ∩ (U ∩ s) = insert g (A ∩ s) := by
  ext v; simp only [mem_inter, mem_insert]
  constructor
  · rintro ⟨rfl | h, _, h2⟩
    · exact .inl rfl
    · exact .inr ⟨h, h2⟩
  · rintro (rfl | ⟨h, h2⟩)
    · exact ⟨.inl rfl, hgU, hgs⟩
    · exact ⟨.inr h, hAU h, h2⟩

lemma ne_of_mem_not {U S : Finset V} {f : V} (hf : f ∈ U) (hS : f ∉ S) : S ≠ U :=
  fun e => hS (e ▸ hf)

/-- **Two adjacent marks.** Alice takes `g` from the adjacent marks lemma; Bob must answer at `f`;
the `g` side wins strongly by induction and the rest loses from scratch by minimality. -/
theorem adj_case (hG : G.IsTree) {U A : Finset V} (hU : Conn G U) (hmin : Min G U)
    (IH : ∀ S ⊆ U, S ≠ U → Conn G S → Good G S) (hAU : A ⊆ U)
    (hW : MB (res (P4 G) U) A (univ \ U)) (hq : ¬ Quick (res (P4 G) U) A (univ \ U))
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : G.Adj a b) :
    SW (res (P4 G) U) A (univ \ U) := by
  obtain ⟨a', b', f, g, hab', haf, hfg, hfU, hgU, hfA, hgA, hga, hfdeg, hwin⟩ :=
    adjacent_marks hG hU hAU hW hq ha hb hab
  have hm : a' ∈ A ∧ b' ∈ A ∧ G.Adj a' b' := by
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  obtain ⟨ha', hb', hab''⟩ := hm
  have hfg' : f ≠ g := hfg.ne
  have hT : ({b', a', f, g} : Finset V) ∈ P4 G :=
    P4_mem hG hab''.symm haf hfg (fun e => hfA (e ▸ hb')) (Ne.symm hga)
  have hfA0 : f ∉ insert g A := by simp [hfg', hfA]
  have hbob0 : ((univ \ U) ∩ U).card ≤ 2 := by
    rw [show (univ \ U) ∩ U = ∅ by ext; simp]; simp
  refine .move g hgA (by simpa using hgU) ⟨f, hfA0, by simpa using hfU⟩
    (fun y _ _ => bob_small res_P4' hbob0 y) (fun y hy1 hy2 => ?_)
  by_cases hyf : y = f
  · rw [hyf]
    have hOne : U ∩ side G f a' ≠ U := ne_of_mem_not hfU fun h =>
      not_mem_side hG.isAcyclic haf.symm (mem_inter.1 h).2
    refine ld_tree (P := U ∩ side G f g) (O := U ∩ side G f a') inter_subset_left
      inter_subset_left (disj_inter (side_nbr_disj hG hfg haf.symm hga))
      (fun h => not_mem_side hG.isAcyclic hfg (mem_inter.1 h).2) hfA0 (insert_subset hgU hAU)
      ?_ ?_ ?_ ?_
    · intro v hv _ hvf
      obtain ⟨p, hfp, hvp⟩ := exists_toward hG hvf
      rcases hfdeg p (hU.toward_mem hG hfU hv hfp hvp) hfp with rfl | rfl
      · exact .inr (mem_inter.2 ⟨hv, hvp⟩)
      · exact .inl (mem_inter.2 ⟨hv, hvp⟩)
    · intro t ht htU hd
      have hft : f ∉ t := by
        intro hf
        obtain ⟨w, hw, hfw⟩ := P4_nbr ht hf
        rcases hfdeg w (htU hw) hfw with rfl | rfl
        · exact disjoint_left.1 hd hw (mem_insert_of_mem ha')
        · exact disjoint_left.1 hd hw (mem_insert_self _ _)
      obtain ⟨v, hv⟩ : t.Nonempty := by rw [← card_pos, P4_card ht]; omega
      obtain ⟨c, hfc, hvc, hsub⟩ := P4_in_side hG ht hft hv
      rcases hfdeg c (hU.toward_mem hG hfU (htU hv) hfc hvc) hfc with rfl | rfl
      · exact .inr (subset_inter htU hsub)
      · exact .inl (subset_inter htU hsub)
    · have hP : U ∩ side G f g ≠ U := ne_of_mem_not hfU fun h =>
        not_mem_side hG.isAcyclic hfg (mem_inter.1 h).2
      refine IH _ inter_subset_left hP (hU.inter (conn_side hG hfg)) _ inter_subset_right ?_
      rw [ins_inter hAU hgU (self_mem_side f g)]; exact hwin
    · refine bob_lose (M := ∅) hfA0 subset_rfl ?_ (empty_subset _)
        (hmin _ inter_subset_left hOne (hU.inter (conn_side hG haf.symm)))
      intro v hv
      simp only [mem_inter, mem_singleton] at hv
      exact absurd (hv.1 ▸ hv.2.2) (not_mem_side hG.isAcyclic haf.symm)
  · refine .win1 f hfA0 (by simp [Ne.symm hyf, hfU]) (complete_of hT
      (quad_sub (hAU hb') (hAU ha') hfU hgU) ?_)
    exact quad_sub (mem_insert_of_mem (mem_insert_of_mem hb'))
      (mem_insert_of_mem (mem_insert_of_mem ha')) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_self _ _))

end ConnectFourTrees
