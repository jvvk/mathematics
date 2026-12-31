import LeanProofs.ConnectFourTrees.Case1

/-!
# Case 2, the lower board

Report, Case 2, first paragraph. The parent `p` of `x` is free, so `B(x) = T(x)`. On the lower
board `T(x)` with `x` marked:

* if `x` has a marked child, the position is quick (rooted adjacent marks lemma, downward bonuses
  failing by minimality of `μ`), `lower_marked`;
* otherwise a winning move from the component rule is a child `b` of `x` (a deeper move `w` would
  make `B(w)` win with `w` added), and after `b` the position is quick against a pass and against
  every reply, `lower_free`.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

section Sides

variable (hG : G.IsTree)

/-- Inside a side not containing the root, the parent of a vertex other than the near end stays
inside. -/
lemma par_in_side {r a b v : V} (hab : G.Adj a b) (hv : v ∈ side G a b) (hvb : v ≠ b)
    (hr : r ∈ side G b a) : par hG r v ∈ side G a b := by
  have hvr : r ≠ v := fun e => disjoint_left.1 (side_disjoint hG.isAcyclic hab) hv (e ▸ hr)
  have hva : v ≠ a := fun e => not_mem_side hG.isAcyclic hab (e ▸ hv)
  refine (side_adj (par_spec hG hvr).1 ?_).1 hv
  intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hva h1
  · exact hvb h1

/-- The subtree of a vertex inside a side not containing the root stays inside. -/
lemma T_in_side {r a b v : V} (hab : G.Adj a b) (hv : v ∈ side G a b) (hr : r ∈ side G b a) :
    T hG r v ⊆ side G a b := by
  have hvr : r ≠ v := fun e => disjoint_left.1 (side_disjoint hG.isAcyclic hab) hv (e ▸ hr)
  by_cases hvb : v = b
  · subst hvb
    rw [T_eq hG hvr, par_eq hG hab.symm hr]
  rw [T_eq hG hvr]
  intro w hw
  by_contra hwa
  have hw2 : w ∈ side G b a := (side_iff_not hG hab.symm w).2 hwa
  have hpv := (par_spec hG hvr).1
  have h1 := conn_side hG hpv.symm a b hab ⟨v, self_mem_side _ _, hv⟩ ⟨w, hw, hw2⟩
  have hp := par_in_side hG hab hv hvb hr
  have h2 := conn_side hG hpv a b hab ⟨par hG r v, self_mem_side _ _, hp⟩
    ⟨r, (par_spec hG hvr).2, hr⟩
  exact disjoint_left.1 (side_disjoint hG.isAcyclic hpv.symm) h1.1 h2.1

end Sides

namespace Ctx

variable {hG : G.IsTree} {U A : Finset V} {r x : V}

lemma Bx_free (c : Ctx hG U A r x) (hp : par hG r x ∉ A) :
    Bv hG U A r x = U ∩ T hG r x := Bv_free hp

/-- Bonuses below `x` fail on any sub-board of `T(x)` whose marks are marks, `x`, or neighbours
of `x`. -/
lemma bonus_fail_x (c : Ctx hG U A r x) {C M : Finset V} (hCT : C ⊆ U ∩ T hG r x)
    (hMC : M ⊆ C) (hM : ∀ v ∈ M, v ∈ A ∨ v = x ∨ G.Adj x v) (hxM : x ∈ M)
    (hMA : ∀ v ∈ C, v ∈ A → v ∈ M) {f g : V} (hfg : G.Adj f g) (hfC : f ∈ C) (hgC : g ∈ C)
    (hfM : f ∉ M) (hgM : g ∉ M) (hxs : x ∉ side G f g) :
    ¬ MB (res (P4 G) (C ∩ side G f g)) (insert g (M ∩ side G f g))
      (univ \ (C ∩ side G f g)) := by
  intro h
  have hgU := (mem_inter.1 (hCT hgC)).1
  refine down_fail c.hAU c.hxmin c.xU c.xr (card_le_card c.Bx_sub) hfg hgU
    (fun h => hfM (hMA f hfC h)) (fun h => hgM (hMA g hgC h)) (mem_inter.1 (hCT hgC)).2 hxs ?_
  refine h.enlarge (insert_subset (mem_inter.2 ⟨hgC, self_mem_side f g⟩)
    (inter_subset_inter_right hMC)) (inter_subset_inter_right (hCT.trans inter_subset_left))
    ?_ (insert_subset (mem_inter.2 ⟨hgU, self_mem_side f g⟩)
      (fun w hw => mem_inter.2 ⟨c.hAU (mem_inter.1 hw).1, (mem_inter.1 hw).2⟩))
  intro w hw
  rcases mem_insert.1 hw with rfl | hw
  · exact mem_insert_self _ _
  obtain ⟨hwM, hws⟩ := mem_inter.1 hw
  rcases hM w hwM with h | rfl | hxw
  · exact mem_insert_of_mem (mem_inter.2 ⟨h, hws⟩)
  · exact absurd hws hxs
  · exact absurd hws (side_not_of_nbr hxw.symm (fun e => hfM (e ▸ hwM))
      (fun e => hfM (e ▸ hxM)) hxs)

/-- With a marked child, the lower board with `x` marked is quick. -/
theorem lower_marked (c : Ctx hG U A r x) (hp : par hG r x ∉ A) {m : V} (hmA : m ∈ A)
    (hxm : G.Adj x m) :
    Quick (res (P4 G) (U ∩ T hG r x)) (insert x (A ∩ (U ∩ T hG r x))) (univ \ (U ∩ T hG r x)) := by
  have hW := c.hx.2.2.2
  rw [c.Bx_free hp] at hW
  have hmp : m ≠ par hG r x := fun e => hp (e ▸ hmA)
  have hmT : m ∈ U ∩ T hG r x := mem_inter.2 ⟨c.hAU hmA,
    T_child_sub hG hxm (.inr hmp) (mem_T_self hG r m)⟩
  have hxT : x ∈ U ∩ T hG r x := mem_inter.2 ⟨c.xU, mem_T_self hG r x⟩
  refine adjacent_rooted hG (c.hU.inter (T_conn hG r x)) (insert_subset hxT inter_subset_right)
    hW (mem_insert_self _ _) (mem_insert_of_mem (mem_inter.2 ⟨hmA, hmT⟩)) hxm ?_
  intro f g hfg hfC hgC hfM hgM hxs
  exact c.bonus_fail_x subset_rfl (insert_subset hxT inter_subset_right)
    (fun v hv => by
      rcases mem_insert.1 hv with rfl | h
      · exact .inr (.inl rfl)
      · exact .inl (mem_inter.1 h).1)
    (mem_insert_self _ _) (fun v hv h => mem_insert_of_mem (mem_inter.2 ⟨h, hv⟩))
    hfg hfC hgC hfM hgM hxs

/-- Without a marked child, a winning move of the lower board is a child `b` of `x`, after which
the lower board is quick against a pass and every reply. -/
theorem lower_free (c : Ctx hG U A r x) (hp : par hG r x ∉ A)
    (hnm : ∀ m ∈ A, G.Adj x m → m = par hG r x)
    (hnc : ¬ Complete (res (P4 G) (U ∩ T hG r x)) (insert x (A ∩ (U ∩ T hG r x)))) :
    ∃ b ∈ U, G.Adj x b ∧ b ≠ par hG r x ∧ b ∉ A ∧
      (∀ z, z ∉ insert b (insert x (A ∩ (U ∩ T hG r x))) →
        Quick (res (P4 G) (U ∩ T hG r x)) (insert b (insert x (A ∩ (U ∩ T hG r x))))
          (insert z (univ \ (U ∩ T hG r x)))) ∧
      (Complete (res (P4 G) (U ∩ T hG r x)) (insert b (insert x (A ∩ (U ∩ T hG r x)))) ∨
        ∀ z ∈ U ∩ T hG r x, z ≠ b → z ∉ insert x (A ∩ (U ∩ T hG r x)) →
          ∃ cc ∈ U ∩ T hG r x, G.Adj z cc ∧ b ∈ side G z cc ∧
            MB (res (P4 G) ((U ∩ T hG r x) ∩ side G z cc))
              (insert b (insert x (A ∩ (U ∩ T hG r x))) ∩ side G z cc)
              (univ \ ((U ∩ T hG r x) ∩ side G z cc))) := by
  classical
  set Tx := U ∩ T hG r x with hTx
  set A' := insert x (A ∩ Tx) with hA'
  have hxr := c.xr
  have hBx : Bv hG U A r x = Tx := c.Bx_free hp
  have hW : MB (res (P4 G) Tx) A' (univ \ Tx) := by
    have := c.hx.2.2.2; rw [hBx] at this; exact this
  have hxT : x ∈ Tx := mem_inter.2 ⟨c.xU, mem_T_self hG r x⟩
  have hA'T : A' ⊆ Tx := insert_subset hxT inter_subset_right
  have hTC : Conn G Tx := c.hU.inter (T_conn hG r x)
  have hpT : par hG r x ∉ T hG r x := by
    rw [T_eq hG hxr]; exact not_mem_side hG.isAcyclic (par_spec hG hxr).1.symm
  obtain ⟨w, hwT, hwA', hw⟩ := comp_rule hG hTC hA'T hW hnc
  have hwx : w ≠ x := fun e => hwA' (e ▸ mem_insert_self _ _)
  have hwU := (mem_inter.1 hwT).1
  have hwA : w ∉ A := fun h => hwA' (mem_insert_of_mem (mem_inter.2 ⟨h, hwT⟩))
  have hwr : r ≠ w := fun e => root_not_mem_T hG hxr (e ▸ (mem_inter.1 hwT).2)
  -- the move is a child of `x`
  have hadj : G.Adj x w := by
    by_contra hna
    obtain ⟨c0, hxc0, hc0p, hwc0⟩ := below_child hG (mem_inter.1 hwT).2 hwx
    have hwc0' : w ≠ c0 := fun e => hna (e ▸ hxc0)
    have hc0p' : c0 ≠ par hG r x := hc0p.resolve_left hxr
    have hc0A : c0 ∉ A := fun h => hc0p' (hnm c0 h hxc0)
    have hTc0 : T hG r c0 = side G x c0 := by
      rw [T_eq hG (child_ne_root hG hxc0 hc0p).symm, par_child hG hxc0 hc0p]
    have hrc0 : r ∈ side G c0 x := by
      have := (par_spec hG (child_ne_root hG hxc0 hc0p).symm).2
      rwa [par_child hG hxc0 hc0p] at this
    have hwc : w ∈ side G x c0 := hTc0 ▸ hwc0
    have hsT : side G x c0 ⊆ T hG r x := hTc0 ▸ T_child_sub hG hxc0 hc0p
    have hxs : x ∉ side G x c0 := not_mem_side hG.isAcyclic hxc0
    -- the nearest free strict ancestor `hh` of `w`, and the component `cc` of `w` below it
    obtain ⟨hh, cc, hhT, hhw, hhA', hhc, hwcc, hBw, hxcc, hlt⟩ : ∃ hh cc, hh ∈ Tx ∧ hh ≠ w ∧
        hh ∉ A' ∧ G.Adj hh cc ∧ w ∈ side G hh cc ∧ Bv hG U A r w = U ∩ side G hh cc ∧
        x ∉ side G hh cc ∧ (Bv hG U A r w).card < (Bv hG U A r x).card := by
      set m := par hG r w with hm
      have hwm : G.Adj w m := (par_spec hG hwr).1
      have hmc : m ∈ side G x c0 := par_in_side hG hxc0 hwc hwc0' hrc0
      have hmU : m ∈ U := c.par_mem hwU hwr
      have hmx : m ≠ x := fun e => hxs (e ▸ hmc)
      have hmr : r ≠ m := fun e => disjoint_left.1 (side_disjoint hG.isAcyclic hxc0) hmc
        (e ▸ hrc0)
      have card_of : ∀ s, s ⊆ side G x c0 →
          (U ∩ s).card < (Bv hG U A r x).card := fun s hs => by
        refine card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨x, mem_Bv c.xU hxr, ?_⟩)
        · intro v hv
          exact c.Bx_sub (mem_inter.2 ⟨(mem_inter.1 hv).1, hsT (hs (mem_inter.1 hv).2)⟩)
        · exact fun h => hxs (hs (mem_inter.1 h).2)
      by_cases hmA : m ∈ A
      · have hmc0 : m ≠ c0 := fun e => hc0A (e ▸ hmA)
        set h2 := par hG r m with hh2
        have hm2 : G.Adj m h2 := (par_spec hG hmr).1
        have h2c := par_in_side hG hxc0 hmc hmc0 hrc0
        have h2A : h2 ∉ A := fun h => c.hind m hmA h2 h hm2
        have h2x : h2 ≠ x := fun e => hxs (e ▸ h2c)
        have hTm : T hG r m = side G h2 m := T_eq hG hmr
        have hTms : side G h2 m ⊆ side G x c0 := hTm ▸ T_in_side hG hxc0 hmc hrc0
        refine ⟨h2, m, mem_inter.2 ⟨c.par_mem hmU hmr, hsT h2c⟩,
          (par_par_ne hwr hmr).symm, by simp [A', h2x, h2A], hm2.symm, ?_, ?_,
          fun h => hxs (hTms h), ?_⟩
        · rw [← hTm]; exact T_sub_par hwr (mem_T_self hG r w)
        · rw [Bv_mark hmA, hTm]
        · rw [Bv_mark hmA, hTm]; exact card_of _ hTms
      · have hTw : T hG r w = side G m w := T_eq hG hwr
        have hTws : side G m w ⊆ side G x c0 := hTw ▸ T_in_side hG hxc0 hwc hrc0
        refine ⟨m, w, mem_inter.2 ⟨hmU, hsT hmc⟩, hwm.ne.symm, by simp [A', hmx, hmA],
          hwm.symm, self_mem_side m w, ?_, fun h => hxs (hTws h), ?_⟩
        · rw [Bv_free hmA, hTw]
        · rw [Bv_free hmA, hTw]; exact card_of _ hTws
    have hhU := (mem_inter.1 hhT).1
    have hAB : A ∩ Bv hG U A r w ⊆ Bv hG U A r w := inter_subset_right
    have hmarks : ∀ s, s ⊆ side G hh cc → insert w A' ∩ s ⊆ insert w (A ∩ Bv hG U A r w) := by
      intro s hs v hv
      obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
      rcases mem_insert.1 hv1 with rfl | hv1
      · exact mem_insert_self _ _
      rcases mem_insert.1 hv1 with rfl | hv1
      · exact absurd (hs hv2) hxcc
      · exact mem_insert_of_mem (mem_inter.2 ⟨(mem_inter.1 hv1).1, by
          rw [hBw]; exact mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hv1).2).1, hs hv2⟩⟩)
    refine not_live c.hxmin hlt ⟨hwU, hwA, Ne.symm hwr, ?_⟩
    rcases hw with hc | ⟨-, hcomp⟩
    · obtain ⟨t, ht, htA⟩ := hc
      obtain ⟨htP, htT⟩ := mem_res.1 ht
      have hwt : w ∈ t := by
        by_contra hwt
        exact hnc ⟨t, ht, fun v hv => (mem_insert.1 (htA hv)).resolve_left
          (fun e => hwt (e ▸ hv))⟩
      have hht : hh ∉ t := fun h => by
        rcases mem_insert.1 (htA h) with e | h'
        · exact hhw e
        · exact hhA' h'
      obtain ⟨c', hhc', hwc', htc'⟩ := P4_in_side hG htP hht hwt
      obtain rfl := toward_unique hG hhc' hhc hwc' hwcc
      refine .won ⟨t, mem_res.2 ⟨htP, ?_⟩, ?_⟩
      · rw [hBw]; exact subset_inter (htT.trans inter_subset_left) htc'
      · exact fun v hv => hmarks _ htc' (mem_inter.2 ⟨htA hv, hv⟩)
    · obtain ⟨c', hc'T, hhc', hwc', hWc⟩ := hcomp hh hhT hhw hhA'
      obtain rfl := toward_unique hG hhc' hhc hwc' hwcc
      refine hWc.enlarge (inter_subset_inter_right (insert_subset hwT hA'T)) ?_ ?_ ?_
      · rw [hBw]; exact inter_subset_inter_right inter_subset_left
      · exact hmarks _ subset_rfl
      · exact insert_subset (mem_Bv hwU hwr) hAB
  have hwp : w ≠ par hG r x := fun e => hpT (e ▸ (mem_inter.1 hwT).2)
  refine ⟨w, hwU, hadj, hwp, hwA, fun z hz => ?_, ?_⟩
  · rcases hw with hc | ⟨hWb, hcomp⟩
    · exact .inl hc
    have hbM : ∀ (M : Finset V), M = insert w A' → ∀ v ∈ M, v ∈ A ∨ v = x ∨ G.Adj x v := by
      intro M hM v hv
      rw [hM] at hv
      rcases mem_insert.1 hv with rfl | hv
      · exact .inr (.inr hadj)
      rcases mem_insert.1 hv with rfl | hv
      · exact .inr (.inl rfl)
      · exact .inl (mem_inter.1 hv).1
    by_cases hzT : z ∈ Tx
    · have hzw : z ≠ w := fun e => hz (e ▸ mem_insert_self _ _)
      have hzA' : z ∉ A' := fun h => hz (mem_insert_of_mem h)
      obtain ⟨cc, hccT, hzc, hwc, hWc⟩ := hcomp z hzT hzw hzA'
      have hzx : z ≠ x := fun e => hzA' (e ▸ mem_insert_self _ _)
      have hxc : x ∈ side G z cc := by
        refine (side_adj hadj.symm ?_).1 hwc
        intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hzw h1.symm
        · exact hzx h2.symm
      set C := Tx ∩ side G z cc
      have hCT : C ⊆ Tx := inter_subset_left
      have hMC : insert w A' ∩ side G z cc ⊆ C := inter_subset_inter_right (insert_subset hwT hA'T)
      have hQ := adjacent_rooted hG (hTC.inter (conn_side hG hzc)) hMC hWc
        (mem_inter.2 ⟨mem_insert_of_mem (mem_insert_self _ _), hxc⟩)
        (mem_inter.2 ⟨mem_insert_self _ _, hwc⟩) hadj
        (fun f g hfg hfC hgC hfM hgM hxs => c.bonus_fail_x hCT hMC
          (fun v hv => hbM _ rfl v (mem_inter.1 hv).1)
          (mem_inter.2 ⟨mem_insert_of_mem (mem_insert_self _ _), hxc⟩)
          (fun v hv h => mem_inter.2 ⟨mem_insert_of_mem (mem_insert_of_mem (mem_inter.2
            ⟨h, (mem_inter.1 hv).1⟩)), (mem_inter.1 hv).2⟩) hfg hfC hgC hfM hgM hxs)
      refine hQ.lift hCT inter_subset_left (fun v hv h => mem_inter.2 ⟨h, (mem_inter.1 hv).2⟩)
        subset_rfl ?_
      intro v hv hvB
      simp only [mem_insert, mem_sdiff, mem_univ, true_and] at hvB ⊢
      rcases hvB with rfl | h
      · exact fun h' => not_mem_side hG.isAcyclic hzc (mem_inter.1 h').2
      · exact fun h' => h (mem_inter.1 h').1
    · have e : insert z (univ \ Tx) = univ \ Tx := insert_eq_of_mem (by simpa using hzT)
      rw [e]
      exact adjacent_rooted hG hTC (insert_subset hwT hA'T) hWb
        (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _) hadj
        (fun f g hfg hfC hgC hfM hgM hxs => c.bonus_fail_x subset_rfl
          (insert_subset hwT hA'T) (hbM _ rfl) (mem_insert_of_mem (mem_insert_self _ _))
          (fun v hv h => mem_insert_of_mem (mem_insert_of_mem (mem_inter.2 ⟨h, hv⟩)))
          hfg hfC hgC hfM hgM hxs)
  · rcases hw with hc | ⟨-, hcomp⟩
    · exact .inl hc
    · exact .inr hcomp

end Ctx

end ConnectFourTrees
