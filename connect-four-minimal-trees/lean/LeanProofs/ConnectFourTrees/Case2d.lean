import LeanProofs.ConnectFourTrees.Case2c

/-!
# Case 2 assembled

`c2_self`: Alice takes the useful child `c0` above Bob's first reply. `c2_deep`: a reply below
a free child. `case2`: the parent of `x` is free.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace Ctx

variable {hG : G.IsTree} {U A : Finset V} {r x : V}

/-- **Alice takes `c0`.** -/
theorem c2_self (c : Ctx hG U A r x) (hp : par hG r x ∉ A)
    (hnc : ¬ Complete (res (P4 G) (U ∩ T hG r x)) (insert x (A ∩ (U ∩ T hG r x))))
    {c0 y : V} (hxc0 : G.Adj x c0) (hc0p : c0 ≠ par hG r x) (hc0A : c0 ∉ A) (hc0U : c0 ∈ U)
    (hyU : y ∈ U) (hyA : y ∉ insert x A) (hyT : y ∈ T hG r c0) (hyc0 : y ≠ c0)
    (hu : (∃ g ∈ U, G.Adj c0 g ∧ g ≠ x ∧ g ∈ A) ∨
      ∃ g1 ∈ U, ∃ g2 ∈ U, G.Adj c0 g1 ∧ G.Adj c0 g2 ∧ g1 ≠ x ∧ g2 ≠ x ∧ g1 ≠ g2) :
    SW (res (P4 G) U) (insert x A) (insert y (univ \ U)) := by
  set p := par hG r x with hp_def
  have hxp : G.Adj x p := (par_spec hG c.xr).1
  have hpU : p ∈ U := c.par_mem c.xU c.xr
  have hpT : p ∉ T hG r x := c.par_not_T
  obtain ⟨q, hqU, hpq, hqx, hqT⟩ := c.exists_q
  have hTc0 := c.child_T hxc0 (.inr hc0p)
  have hc0T : side G x c0 ⊆ T hG r x := hTc0 ▸ c.child_sub hxc0 hc0p
  have hyc : y ∈ side G x c0 := hTc0 ▸ hyT
  have hpc0 : p ≠ c0 := fun e => hpT (by rw [e]; exact hc0T (self_mem_side x c0))
  have hpy : p ≠ y := fun e => hpT (by rw [e]; exact hc0T hyc)
  have hqy : q ≠ y := fun e => hqT (by rw [e]; exact hc0T hyc)
  have hqp : q ≠ p := hpq.ne.symm
  have hyx : y ≠ x := fun e => not_mem_side hG.isAcyclic hxc0 (e ▸ hyc)
  have hyA' : y ∉ A := fun h => hyA (mem_insert_of_mem h)
  refine .move c0 (by simp [hxc0.ne.symm, hc0A]) (by simp [Ne.symm hyc0, hc0U])
    ⟨p, by simp [hpc0, hxp.ne.symm, hp], by simp [hpy, hpU]⟩ (fun r2 _ _ => bob1 r2)
    (fun r2 hr1 hr2 => ?_)
  have hr2' := hr2
  simp only [mem_insert, mem_sdiff, mem_univ, true_and, not_or, not_not] at hr2'
  have hr1' := hr1
  simp only [mem_insert, not_or] at hr1'
  have hr2U : r2 ∈ U := hr2'.2
  have hr2y : r2 ≠ y := hr2'.1
  have hr2x : r2 ≠ x := hr1'.2.1
  set A2 := insert c0 (insert x A) with hA2
  have hA2c0 : c0 ∈ A2 := mem_insert_self _ _
  have hA2x : x ∈ A2 := mem_insert_of_mem (mem_insert_self _ _)
  by_cases hav : ∃ cc ∈ U, G.Adj c0 cc ∧ cc ≠ x ∧ cc ≠ y ∧ cc ≠ r2
  · obtain ⟨cc, hccU, hc0cc, hccx, hccy, hccr⟩ := hav
    have hccs : cc ∈ side G x c0 := by
      refine (side_adj hc0cc ?_).1 (self_mem_side x c0)
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxc0.ne h1.symm
      · exact hccx h2
    have hccT := hc0T hccs
    have hccp : cc ≠ p := fun e => hpT (by rw [← e]; exact hccT)
    have hccq : q ≠ cc := fun e => hqT (by rw [e]; exact hccT)
    have hccc0 : cc ≠ c0 := hc0cc.ne.symm
    have cplc : ∀ u (K : Finset V), u ∈ U → G.Adj u x → u ≠ c0 → u ∈ K → cc ∈ K → A2 ⊆ K →
        Complete (res (P4 G) U) K := fun u K huU hux huc hu' hcc hK =>
      complete_of (P4_mem hG hux hxc0 hc0cc huc (Ne.symm hccx)) (quad_sub huU c.xU hc0U hccU)
        (quad_sub hu' (hK hA2x) (hK hA2c0) hcc)
    have cplq : ∀ (K : Finset V), q ∈ K → p ∈ K → A2 ⊆ K → Complete (res (P4 G) U) K :=
      fun K hq' hp' hK => complete_of (P4_mem hG hpq.symm hxp.symm hxc0 hqx hpc0)
        (quad_sub hqU hpU c.xU hc0U) (quad_sub hq' hp' (hK hA2x) (hK hA2c0))
    have hpA2 : p ∉ A2 := by simp [A2, hpc0, hxp.ne.symm, hp]
    have hK2 : ∀ u v, A2 ⊆ insert u (insert v A2) := fun u v =>
      (subset_insert _ _).trans (subset_insert _ _)
    have pivotp : r2 ≠ p → r2 ≠ q → Quick (res (P4 G) U) A2 (insert r2 (insert y (univ \ U))) :=
      fun h1 h2 => quick_of_two (p := p) (q := q) (d := cc) hpA2 (nB hpU (Ne.symm h1) hpy)
        (nB hqU (Ne.symm h2) hqy) (nB hccU hccr hccy) hqp hccp hccq
        (cplq _ (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) (hK2 _ _))
        (cplc p _ hpU hxp.symm hpc0 (mem_insert_of_mem (mem_insert_self _ _))
          (mem_insert_self _ _) (hK2 _ _))
    refine (show Quick (res (P4 G) U) A2 (insert r2 (insert y (univ \ U))) from ?_).sw
      (fun w => bob2 w)
    by_cases hl : ∃ ℓ ∈ A, G.Adj x ℓ
    · obtain ⟨ℓ, hℓA, hxℓ⟩ := hl
      have hℓc : ℓ ≠ c0 := fun e => hc0A (e ▸ hℓA)
      have hℓA2 : ℓ ∈ A2 := by simp [A2, hℓA]
      by_cases hccA : cc ∈ A
      · exact .inl (cplc ℓ A2 (c.hAU hℓA) hxℓ.symm hℓc hℓA2 (by simp [A2, hccA]) subset_rfl)
      · exact .inr (.inl ⟨cc, by simp [A2, hccc0, hccx, hccA], nB hccU hccr hccy,
          cplc ℓ _ (c.hAU hℓA) hxℓ.symm hℓc (mem_insert_of_mem hℓA2) (mem_insert_self _ _)
            (subset_insert _ _)⟩)
    by_cases hext : ∃ b' ∈ U, G.Adj x b' ∧ b' ≠ p ∧ b' ≠ c0 ∧
        ∃ b'' ∈ U, G.Adj b' b'' ∧ b'' ≠ x
    · obtain ⟨b', hb'U, hxb', hb'p, hb'c, b'', hb''U, hbb, hb''x⟩ := hext
      have hb'A : b' ∉ A := fun h => hl ⟨b', h, hxb'⟩
      have hTb' := c.child_T hxb' (.inr hb'p)
      have hb'T : side G x b' ⊆ T hG r x := hTb' ▸ c.child_sub hxb' hb'p
      have hdis : Disjoint (side G x b') (side G x c0) := side_nbr_disj hG hxb' hxc0 hb'c
      have hb''s : b'' ∈ side G x b' := by
        refine (side_adj hbb ?_).1 (self_mem_side x b')
        intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxb'.ne h1.symm
        · exact hb''x h2
      by_cases hr : r2 = p ∨ r2 = q
      · have hr2T : r2 ∉ T hG r x := by rcases hr with rfl | rfl; exacts [hpT, hqT]
        refine quick_of_two (p := b') (q := b'') (d := cc)
          (by simp [A2, hb'c, hxb'.ne.symm, hb'A])
          (nB hb'U (fun e => hr2T (by rw [← e]; exact hb'T (self_mem_side x b')))
            (fun e => disjoint_left.1 hdis (self_mem_side x b') (by rw [e]; exact hyc)))
          (nB hb''U (fun e => hr2T (by rw [← e]; exact hb'T hb''s))
            (fun e => disjoint_left.1 hdis hb''s (by rw [e]; exact hyc)))
          (nB hccU hccr hccy) hbb.ne.symm
          (fun e => disjoint_left.1 hdis (self_mem_side x b') (by rw [← e]; exact hccs))
          (fun e => disjoint_left.1 hdis hb''s (by rw [e]; exact hccs)) ?_ ?_
        · exact complete_of (P4_mem hG hbb.symm hxb'.symm hxc0 hb''x hb'c)
            (quad_sub hb''U hb'U c.xU hc0U) (quad_sub (mem_insert_self _ _)
              (mem_insert_of_mem (mem_insert_self _ _)) (hK2 _ _ hA2x) (hK2 _ _ hA2c0))
        · exact cplc b' _ hb'U hxb'.symm hb'c (mem_insert_of_mem (mem_insert_self _ _))
            (mem_insert_self _ _) (hK2 _ _)
      · push Not at hr; exact pivotp hr.1 hr.2
    · have hleafs : ∀ b' ∈ U, G.Adj x b' → b' ≠ p → b' ≠ c0 → ∀ b'' ∈ U, G.Adj b' b'' →
          b'' = x := fun b' h1 h2 h3 h4 b'' h5 h6 =>
        by_contra fun h7 => hext ⟨b', h1, h2, h3, h4, b'', h5, h6, h7⟩
      have hnm : ∀ m ∈ A, G.Adj x m → m = p := fun m h1 h2 => absurd ⟨m, h1, h2⟩ hl
      obtain ⟨bL, hbLU, hxbL, hbLp, hbLA, hQb, hC⟩ := c.lower_free hp hnm hnc
      have hbL := c.lower_child_eq hp hnc hxc0 hc0p hc0A hc0U hleafs hbLU hxbL hbLp hbLA hC
      rw [hbL] at hQb
      have hQc := hQb y (by simp [hyc0, hyx, hyA'])
      by_cases hr2T : r2 ∈ T hG r x
      · exact pivotp (fun e => hpT (by rw [← e]; exact hr2T))
          (fun e => hqT (by rw [← e]; exact hr2T))
      · refine hQc.lift inter_subset_left
          (insert_subset_insert _ (insert_subset_insert _ inter_subset_left)) ?_
          (subset_insert _ _) ?_
        · intro v hv h
          simp only [A2, mem_insert] at h ⊢
          rcases h with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (mem_inter.2 ⟨h, hv⟩))
        · intro v hv h
          rcases mem_insert.1 h with rfl | h
          · exact absurd (mem_inter.1 hv).2 hr2T
          rcases mem_insert.1 h with rfl | h
          · exact mem_insert_self _ _
          · exact absurd (mem_inter.1 hv).1 (mem_sdiff.1 h).2
  · have hch : ∀ e ∈ U, G.Adj c0 e → e ≠ x → e ≠ y → e = r2 := fun e h1 h2 h3 h4 =>
      by_contra fun h5 => hav ⟨e, h1, h2, h3, h4, h5⟩
    have hdeg : ∀ e ∈ U, G.Adj c0 e → e = x ∨ e = y ∨ e = r2 := fun e h1 h2 => by
      by_cases h3 : e = x
      · exact .inl h3
      by_cases h4 : e = y
      · exact .inr (.inl h4)
      exact .inr (.inr (hch e h1 h2 h3 h4))
    have hr2A : r2 ∉ A := hr1'.2.2
    obtain ⟨hcy, hcr, hyr⟩ : G.Adj c0 y ∧ G.Adj c0 r2 ∧ y ≠ r2 := by
      rcases hu with ⟨g, hgU, hcg, hgx, hgA⟩ | ⟨g1, h1U, g2, h2U, hc1, hc2, h1x, h2x, h12⟩
      · exfalso
        rcases hdeg g hgU hcg with h | h | h
        · exact hgx h
        · exact hyA' (h ▸ hgA)
        · exact hr2A (h ▸ hgA)
      · rcases hdeg g1 h1U hc1 with h | h | h
        · exact absurd h h1x
        · rcases hdeg g2 h2U hc2 with h' | h' | h'
          · exact absurd h' h2x
          · exact absurd (h.trans h'.symm) h12
          · exact ⟨h ▸ hc1, h' ▸ hc2, fun e => h12 (h.trans (e.trans h'.symm))⟩
        · rcases hdeg g2 h2U hc2 with h' | h' | h'
          · exact absurd h' h2x
          · exact ⟨h' ▸ hc2, h ▸ hc1, fun e => h12 (h.trans (e.symm.trans h'.symm))⟩
          · exact absurd (h.trans h'.symm) h12
    exact c.c2_split hxc0 hc0p hc0A hc0U hyU hr2U (by simp [hyc0, hyx, hyA']) hr1 hcy hcr hyr
      hyx hr2x hdeg

/-- **A reply below a free child.** -/
theorem c2_deep (c : Ctx hG U A r x) (hp : par hG r x ∉ A)
    (hnc : ¬ Complete (res (P4 G) (U ∩ T hG r x)) (insert x (A ∩ (U ∩ T hG r x))))
    {c0 y : V} (hxc0 : G.Adj x c0) (hc0p : c0 ≠ par hG r x) (hc0A : c0 ∉ A) (hyU : y ∈ U)
    (hyA : y ∉ insert x A) (hyT : y ∈ T hG r c0) (hyc0 : y ≠ c0) :
    SW (res (P4 G) U) (insert x A) (insert y (univ \ U)) := by
  have hTc0 := c.child_T hxc0 (.inr hc0p)
  have hc0U : c0 ∈ U := c.hU.toward_mem hG c.xU hyU hxc0 (hTc0 ▸ hyT)
  by_cases hQy : Quick (res (P4 G) U) (insert x A) (insert y (univ \ U))
  · refine quick_sw hQy ?_
    rw [insert_eq]; exact card_bob _ (by simp)
  obtain ⟨q, hqU, hpq, hqx, hqT⟩ := c.exists_q
  have hpT := c.par_not_T
  have hyc : y ∈ side G x c0 := hTc0 ▸ hyT
  have hml : ∀ a ∈ A, G.Adj x a → ∀ w ∈ U, G.Adj a w → w = x := by
    intro a ha hxa w hw haw
    by_contra hwx
    have hac0 : a ≠ c0 := fun e => hc0A (e ▸ ha)
    have hws : w ∈ side G x a := by
      refine (side_adj haw ?_).1 (self_mem_side x a)
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxa.ne h1.symm
      · exact hwx h2
    have hwy : w ≠ y := fun e => disjoint_left.1 (side_nbr_disj hG hxa hxc0 hac0) hws
      (by rw [e]; exact hyc)
    have hpU := c.par_mem c.xU c.xr
    have hpy : par hG r x ≠ y := fun e => hpT (by rw [e]; exact (c.child_sub hxc0 hc0p) hyT)
    have hqy : q ≠ y := fun e => hqT (by rw [e]; exact (c.child_sub hxc0 hc0p) hyT)
    exact hQy (c.quick_via_p hp hqU hpq hqx hqT ha hxa hw haw hwx (by simp [hpy, hpU])
      (by simp [hqy, hqU]) (by simp [hwy, hw]))
  set Tx := U ∩ T hG r x
  set A' := insert x (A ∩ Tx)
  have hxT : x ∈ Tx := mem_inter.2 ⟨c.xU, mem_T_self hG r x⟩
  have hA'T : A' ⊆ Tx := insert_subset hxT inter_subset_right
  have hWx : MB (res (P4 G) Tx) A' (univ \ Tx) := by
    have := c.hx.2.2.2; rw [c.Bx_free hp] at this; exact this
  have hM : ∀ v ∈ A', v ∈ A ∨ v = x ∨ G.Adj x v := fun v hv => by
    rcases mem_insert.1 hv with rfl | h
    · exact .inr (.inl rfl)
    · exact .inl (mem_inter.1 h).1
  obtain ⟨b, hbT, hbA', hxb, hub⟩ := useful_child hG (c.hU.inter (T_conn hG r x)) hA'T hWx
    (mem_insert_self x _)
    (fun ℓ hℓ hxℓ w hw hℓw => by
      rcases mem_insert.1 hℓ with rfl | h
      · exact absurd rfl hxℓ.ne
      · exact hml ℓ (mem_inter.1 h).1 hxℓ w (mem_inter.1 hw).1 hℓw)
    (fun f g hxf hfg hfC hgC hfM hgM hgx => c.bonus_fail_x subset_rfl hA'T hM
      (mem_insert_self _ _) (fun v hv h => mem_insert_of_mem (mem_inter.2 ⟨h, hv⟩))
      hfg hfC hgC hfM hgM (nbr_not_side hG hxf hfg hgx))
  have hbU := (mem_inter.1 hbT).1
  have hbp : b ≠ par hG r x := fun e => hpT (e ▸ (mem_inter.1 hbT).2)
  have hbA : b ∉ A := fun h => hbA' (mem_insert_of_mem (mem_inter.2 ⟨h, hbT⟩))
  have hu' : (∃ g ∈ U, G.Adj b g ∧ g ≠ x ∧ g ∈ A) ∨
      ∃ g1 ∈ U, ∃ g2 ∈ U, G.Adj b g1 ∧ G.Adj b g2 ∧ g1 ≠ x ∧ g2 ≠ x ∧ g1 ≠ g2 := by
    rcases hub with ⟨g, hgT, hbg, hgx, hgA⟩ | ⟨g1, h1T, g2, h2T, hb1, hb2, h1x, h2x, h12⟩
    · refine .inl ⟨g, (mem_inter.1 hgT).1, hbg, hgx, ?_⟩
      rcases mem_insert.1 hgA with e | h
      · exact absurd e hgx
      · exact (mem_inter.1 h).1
    · exact .inr ⟨g1, (mem_inter.1 h1T).1, g2, (mem_inter.1 h2T).1, hb1, hb2, h1x, h2x, h12⟩
  by_cases hbc : b = c0
  · rw [hbc] at hu'
    exact c.c2_self hp hnc hxc0 hc0p hc0A hc0U hyU hyA hyT hyc0 hu'
  · exact c.c2_other hp hxc0 hc0p hc0A hc0U hyU hyA hyT hyc0 hbU hxb hbp hbA hbc hu'

end Ctx

/-- **Case 2**: the parent of `x` is free. -/
theorem case2 {hG : G.IsTree} {U A : Finset V} {r x : V} (c : Ctx hG U A r x)
    (hp : par hG r x ∉ A) : SW (res (P4 G) U) A (univ \ U) := by
  have hxp : G.Adj x (par hG r x) := (par_spec hG c.xr).1
  have hpU := c.par_mem c.xU c.xr
  by_cases hcx : Complete (res (P4 G) U) (insert x A)
  · exact .win1 x c.xA (by simpa using c.xU) hcx
  have hnc : ¬ Complete (res (P4 G) (U ∩ T hG r x)) (insert x (A ∩ (U ∩ T hG r x))) :=
    fun h => hcx ((h.mono_H fun t ht => mem_res.2 ⟨(mem_res.1 ht).1,
      (mem_res.1 ht).2.trans inter_subset_left⟩).mono (insert_subset_insert _ inter_subset_left))
  refine .move x c.xA (by simpa using c.xU) ⟨par hG r x, by simp [hxp.ne.symm, hp],
    by simpa using hpU⟩ (fun y _ _ => c.bob0 y) (fun y hy1 hy2 => ?_)
  have hyU : y ∈ U := by simpa using hy2
  have hyA : y ∉ A := fun h => hy1 (mem_insert_of_mem h)
  by_cases hyT : y ∈ T hG r x
  · have hyx : y ≠ x := fun e => hy1 (e ▸ mem_insert_self _ _)
    by_cases hxy : G.Adj x y
    · have hyp : y ≠ par hG r x := fun e => c.par_not_T (e ▸ hyT)
      exact child_reply hG c.hU c.IH c.hAU c.hW c.xU hyU c.xA hyA hxy
        (c.child_not_live hyU hyA hxy hyp)
    obtain ⟨c0, hxc0, hc0, hyc0'⟩ := below_child hG hyT hyx
    have hc0p := hc0.resolve_left c.xr
    have hyc0 : y ≠ c0 := fun e => hxy (e ▸ hxc0)
    by_cases hc0A : c0 ∈ A
    · exact c.c2_mark hp hc0A hxc0 hyU hy1 hyc0' hyc0
    · exact c.c2_deep hp hnc hxc0 hc0p hc0A hyU hy1 hyc0' hyc0
  · exact c.c2_out hp hnc hyU hy1 hyT

end ConnectFourTrees
