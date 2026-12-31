import LeanProofs.ConnectFourTrees.Case2b

/-!
# Case 2: Alice takes the free child `c0`

The last two paragraphs of the report's Case 2: the star argument that the lower board's
winning child is `c0` (`lower_child_eq`), the split when Bob holds both children of `c0`
(`c2_split`), and the assembled step (`c2_self`).
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace Ctx

variable {hG : G.IsTree} {U A : Finset V} {r x : V}

/-- **Star argument.** If every child of `x` other than `c0` is a leaf, the lower board's winning
child is `c0`: the side of `c0` containing any other child is a star and has no target. -/
lemma lower_child_eq (c : Ctx hG U A r x) (hp : par hG r x ∉ A)
    (hnc : ¬ Complete (res (P4 G) (U ∩ T hG r x)) (insert x (A ∩ (U ∩ T hG r x))))
    {c0 bL : V} (hxc0 : G.Adj x c0) (hc0p : c0 ≠ par hG r x) (hc0A : c0 ∉ A) (hc0U : c0 ∈ U)
    (hleafs : ∀ b' ∈ U, G.Adj x b' → b' ≠ par hG r x → b' ≠ c0 → ∀ b'' ∈ U, G.Adj b' b'' →
      b'' = x)
    (hbLU : bL ∈ U) (hxbL : G.Adj x bL) (hbLp : bL ≠ par hG r x) (hbLA : bL ∉ A)
    (hC : Complete (res (P4 G) (U ∩ T hG r x)) (insert bL (insert x (A ∩ (U ∩ T hG r x)))) ∨
        ∀ z ∈ U ∩ T hG r x, z ≠ bL → z ∉ insert x (A ∩ (U ∩ T hG r x)) →
          ∃ cc ∈ U ∩ T hG r x, G.Adj z cc ∧ bL ∈ side G z cc ∧
            MB (res (P4 G) ((U ∩ T hG r x) ∩ side G z cc))
              (insert bL (insert x (A ∩ (U ∩ T hG r x))) ∩ side G z cc)
              (univ \ ((U ∩ T hG r x) ∩ side G z cc))) :
    bL = c0 := by
  by_contra hne
  set Tx := U ∩ T hG r x
  set S := Tx ∩ side G c0 x
  have hstar : ∀ v ∈ S, v ≠ x → ∀ w ∈ S, G.Adj v w → w = x := by
    intro v hv hvx w hw hvw
    obtain ⟨hvT, hvs⟩ := mem_inter.1 hv
    obtain ⟨c', hxc', hc', hvc'⟩ := below_child hG (mem_inter.1 hvT).2 hvx
    have hc'p : c' ≠ par hG r x := hc'.resolve_left c.xr
    have hTc' := c.child_T hxc' (.inr hc'p)
    have hc'c0 : c' ≠ c0 := by
      rintro rfl
      exact disjoint_left.1 (side_disjoint hG.isAcyclic hxc') (hTc' ▸ hvc') hvs
    have hc'U : c' ∈ U := c.hU.toward_mem hG c.xU (mem_inter.1 hvT).1 hxc' (hTc' ▸ hvc')
    have hleaf := hleafs c' hc'U hxc' hc'p hc'c0
    have hvc : v = c' := by
      by_contra hvc
      obtain ⟨e, hce, hve⟩ := exists_toward hG hvc
      have he := hleaf e (c.hU.toward_mem hG hc'U (mem_inter.1 hvT).1 hce hve) hce
      subst he
      exact disjoint_left.1 (side_disjoint hG.isAcyclic hxc') (hTc' ▸ hvc') hve
    subst hvc
    exact hleaf w (mem_inter.1 (mem_inter.1 hw).1).1 hvw
  have hbLs : bL ∈ side G c0 x :=
    side_nest hG.isAcyclic hxc0.symm hxbL hne (self_mem_side x bL)
  have hc0A' : c0 ∉ insert x (A ∩ Tx) := by
    simp only [mem_insert, mem_inter, not_or]; exact ⟨hxc0.ne.symm, fun h => hc0A h.1⟩
  have hc0T : c0 ∈ Tx := mem_inter.2 ⟨hc0U, c.child_sub hxc0 hc0p (mem_T_self hG r c0)⟩
  rcases hC with ⟨t, ht, htA⟩ | hcomp
  · obtain ⟨htP, htT⟩ := mem_res.1 ht
    have hbt : bL ∈ t := by
      by_contra hbt
      exact hnc ⟨t, ht, fun v hv => (mem_insert.1 (htA hv)).resolve_left
        (fun e => hbt (e ▸ hv))⟩
    have hc0t : c0 ∉ t := fun h => by
      rcases mem_insert.1 (htA h) with e | h'
      · exact hne e.symm
      · exact hc0A' h'
    obtain ⟨e, hc0e, hbe, hte⟩ := P4_in_side hG htP hc0t hbt
    obtain rfl := toward_unique hG hc0e hxc0.symm hbe hbLs
    exact no_star_target htP (subset_inter htT hte) hstar
  · obtain ⟨cc, -, hc0cc, hbcc, hW⟩ := hcomp c0 hc0T (Ne.symm hne) hc0A'
    obtain rfl := toward_unique hG hc0cc hxc0.symm hbcc hbLs
    obtain ⟨t, ht⟩ := hW.has_target
    exact no_star_target (mem_res.1 ht).1 (mem_res.1 ht).2 hstar

/-- **Bob holds both children of `c0`.** -/
theorem c2_split (c : Ctx hG U A r x) {c0 y r2 : V} (hxc0 : G.Adj x c0)
    (hc0p : c0 ≠ par hG r x) (hc0A : c0 ∉ A) (hc0U : c0 ∈ U) (hyU : y ∈ U) (hr2U : r2 ∈ U)
    (hyA : y ∉ insert c0 (insert x A)) (hr2A : r2 ∉ insert c0 (insert x A))
    (hcy : G.Adj c0 y) (hcr : G.Adj c0 r2) (hyr : y ≠ r2) (hyx : y ≠ x) (hrx : r2 ≠ x)
    (hdeg : ∀ e ∈ U, G.Adj c0 e → e = x ∨ e = y ∨ e = r2) :
    SW (res (P4 G) U) (insert c0 (insert x A)) (insert r2 (insert y (univ \ U))) := by
  have hpc0 : par hG r c0 = x := par_child hG hxc0 (.inr hc0p)
  have hTc0 : T hG r c0 = side G x c0 := c.child_T hxc0 (.inr hc0p)
  have hc0T : T hG r c0 ⊆ T hG r x := c.child_sub hxc0 hc0p
  have hxTc0 : x ∉ T hG r c0 := hTc0 ▸ not_mem_side hG.isAcyclic hxc0
  have hc0r : r ≠ c0 := (child_ne_root hG hxc0 (.inr hc0p)).symm
  -- the two children of `c0` are not live
  have gl : ∀ w, G.Adj c0 w → w ≠ x → w ∈ U → w ∉ A →
      ¬ MB (res (P4 G) (U ∩ side G c0 w)) (insert w (A ∩ side G c0 w))
        (univ \ (U ∩ side G c0 w)) := by
    intro w hcw hwx hwU hwA
    have hw : r = c0 ∨ w ≠ par hG r c0 := .inr (by rw [hpc0]; exact hwx)
    have hTw : T hG r w = side G c0 w := c.child_T hcw hw
    have := c.sub_not_live hwU hwA (child_ne_root hG hcw hw).symm
      (by rw [par_child hG hcw hw]; exact hc0A) ((T_child_sub hG hcw hw).trans hc0T)
      (fun h => hxTc0 (T_child_sub hG hcw hw h))
    rwa [hTw] at this
  have hyA' : y ∉ A := fun h => hyA (by simp [h])
  have hrA' : r2 ∉ A := fun h => hr2A (by simp [h])
  have hyc0 : y ≠ c0 := hcy.ne.symm
  have hrc0 : r2 ≠ c0 := hcr.ne.symm
  set P := U ∩ side G c0 x
  set O1 := U ∩ side G c0 y
  set O2 := U ∩ side G c0 r2
  have dxy := side_nbr_disj hG hxc0.symm hcy (Ne.symm hyx)
  have dxr := side_nbr_disj hG hxc0.symm hcr (Ne.symm hrx)
  have dyr := side_nbr_disj hG hcy hcr hyr
  have hc0s : ∀ e, G.Adj c0 e → c0 ∉ side G c0 e := fun e he => not_mem_side hG.isAcyclic he
  rw [show insert r2 (insert y (univ \ U)) = ({r2, y} : Finset V) ∪ (univ \ U) from
    ins2_union r2 y]
  refine ld_set (P := P) (O := O1 ∪ O2) inter_subset_left
    (union_subset inter_subset_left inter_subset_left)
    (disjoint_union_right.2 ⟨disj_inter dxy, disj_inter dxr⟩) ?_ ?_
    (insert_subset hc0U (insert_subset c.xU c.hAU)) ?_ ?_ ?_ ?_
  · rw [Finset.disjoint_left]; intro v hv hvP
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact disjoint_left.1 dxr (mem_inter.1 hvP).2 (self_mem_side c0 _)
    · exact disjoint_left.1 dxy (mem_inter.1 hvP).2 (self_mem_side c0 _)
  · rw [Finset.disjoint_left]; intro v hv hvA
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hr2A hvA
    · exact hyA hvA
  · intro v hv hvA hvY
    have hvc : v ≠ c0 := fun e => hvA (e ▸ mem_insert_self _ _)
    obtain ⟨e, hce, hve⟩ := exists_toward hG hvc
    rcases hdeg e (c.hU.toward_mem hG hc0U hv hce hve) hce with rfl | rfl | rfl
    · exact .inl (mem_inter.2 ⟨hv, hve⟩)
    · exact .inr (mem_union_left _ (mem_inter.2 ⟨hv, hve⟩))
    · exact .inr (mem_union_right _ (mem_inter.2 ⟨hv, hve⟩))
  · intro t ht htU hd
    have hc0t : c0 ∉ t := fun h => disjoint_left.1 hd h (mem_insert_self _ _)
    obtain ⟨v, hv⟩ : t.Nonempty := by rw [← card_pos, P4_card ht]; omega
    obtain ⟨e, hce, hve, hte⟩ := P4_in_side hG ht hc0t hv
    rcases hdeg e (c.hU.toward_mem hG hc0U (htU hv) hce hve) hce with rfl | rfl | rfl
    · exact .inl (subset_inter htU hte)
    · exact .inr ((subset_inter htU hte).trans subset_union_left)
    · exact .inr ((subset_inter htU hte).trans subset_union_right)
  · have hc0P : c0 ∉ P := fun h => hc0s x hxc0.symm (mem_inter.1 h).2
    have e1 : insert c0 (insert x A) ∩ P = insert x (A ∩ side G c0 x) := by
      rw [insert_inter_of_notMem hc0P, ins_inter c.hAU c.xU (self_mem_side c0 x)]
    have hne : P ≠ U := ne_of_mem_not hc0U hc0P
    have hWP := (edge_pairing hG c.hAU c.hW c.xU hc0U c.xA hc0A hxc0).resolve_right
      (c.child_not_live hc0U hc0A hxc0 hc0p)
    rw [e1]
    exact c.IH P inter_subset_left hne (c.hU.inter (conn_side hG hxc0.symm)) _
      (insert_subset (mem_inter.2 ⟨c.xU, self_mem_side c0 x⟩)
        (fun v hv => mem_inter.2 ⟨c.hAU (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩)) hWP
  · have hY : ∀ v ∈ ({r2, y} : Finset V), v ∉ insert c0 (insert x A) := by
      intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hr2A
      · exact hyA
    have hl : ∀ w, w ∈ ({r2, y} : Finset V) → G.Adj c0 w → w ≠ x → w ∈ U → w ∉ A →
        ∀ (Ow : Finset V), Ow = U ∩ side G c0 w →
        (∀ v ∈ ({r2, y} : Finset V), v ∈ Ow → v = w) →
        ¬ MB (res (P4 G) Ow) ((({r2, y} : Finset V) ∩ (O1 ∪ O2)) ∩ Ow)
          ((insert c0 (insert x A) ∪ (univ \ (O1 ∪ O2))) ∪ (univ \ Ow)) := by
      intro w hwY hcw hwx hwU hwA Ow hOw honly h
      subst hOw
      apply gl w hcw hwx hwU hwA
      refine h.mono ?_ _ _ ?_ ?_ subset_union_right
      · rw [Finset.disjoint_left]; intro v hv hv'
        simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and] at hv hv'
        rcases hv' with (h1 | h1) | h1
        · exact hY v hv.1.1 h1
        · exact h1 hv.1.2
        · exact h1 hv.2
      · rw [Finset.disjoint_left]; intro v hv hv'
        refine (mem_sdiff.1 hv').2 ?_
        rcases mem_insert.1 hv with rfl | hv
        · exact mem_inter.2 ⟨hwU, self_mem_side c0 v⟩
        · exact mem_inter.2 ⟨c.hAU (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩
      · intro v hv
        have := honly v (mem_inter.1 (mem_inter.1 hv).1).1 (mem_inter.1 hv).2
        subst this; exact mem_insert_self _ _
    refine lose_union subset_union_left subset_union_right (disj_inter dyr) ?_ ?_
      (hl y (by simp) hcy hyx hyU hyA' O1 rfl ?_) (hl r2 (by simp) hcr hrx hr2U hrA' O2 rfl ?_)
    · rw [Finset.disjoint_left]; intro v hv hv'
      simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and] at hv hv'
      rcases hv' with h1 | h1
      · exact hY v hv.1 h1
      · exact h1 hv.2
    · intro t ht htO
      have hc0t : c0 ∉ t := fun h => by
        rcases mem_union.1 (htO h) with h' | h'
        · exact hc0s y hcy (mem_inter.1 h').2
        · exact hc0s r2 hcr (mem_inter.1 h').2
      obtain ⟨v, hv⟩ : t.Nonempty := by rw [← card_pos, P4_card ht]; omega
      have hvU : v ∈ U := by
        rcases mem_union.1 (htO hv) with h' | h' <;> exact (mem_inter.1 h').1
      have htU : t ⊆ U := fun w hw => by
        rcases mem_union.1 (htO hw) with h' | h' <;> exact (mem_inter.1 h').1
      obtain ⟨e, hce, hve, hte⟩ := P4_in_side hG ht hc0t hv
      rcases hdeg e (c.hU.toward_mem hG hc0U hvU hce hve) hce with rfl | rfl | rfl
      · exfalso
        rcases mem_union.1 (htO hv) with h' | h'
        · exact disjoint_left.1 dxy hve (mem_inter.1 h').2
        · exact disjoint_left.1 dxr hve (mem_inter.1 h').2
      · exact .inl (subset_inter htU hte)
      · exact .inr (subset_inter htU hte)
    · intro v hv hvO; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact absurd (mem_inter.1 hvO).2 (disjoint_right.1 dyr (self_mem_side c0 v))
      · rfl
    · intro v hv hvO; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · rfl
      · exact absurd (mem_inter.1 hvO).2 (disjoint_left.1 dyr (self_mem_side c0 v))

end Ctx

end ConnectFourTrees
