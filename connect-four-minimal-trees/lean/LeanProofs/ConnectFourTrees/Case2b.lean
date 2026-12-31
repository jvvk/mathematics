import LeanProofs.ConnectFourTrees.Case2a

/-!
# Case 2: a reply below a free child

Report, Case 2, last four paragraphs. Bob's first reply `y` is strictly below a free child `c0`
of `x`. Unless the position is already quick, marked children of `x` are leaves, so the lower
board has a useful free child `b`.

* `b ≠ c0` (`c2_other`): Alice takes `b`; the free neighbours `p, c0` of `x` and the marked child
  or two children of `b` give an immediate win or a fork after any reply.
* `b = c0` (`c2_self`): Alice takes `c0`. If `c0` keeps an available child after Bob's second
  move, the position is quick (a marked leaf at `x`, or two disjoint extensions on the `x` side,
  or else the lower board's winning child is `c0` and the lower board is quick). Otherwise Bob holds
  both children of `c0`; their subtrees lose with their roots given, and the rest wins by
  induction, separated by Alice's `c0`.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma MB.has_target {H : Finset (Finset V)} {A B : Finset V} (h : MB H A B) : ∃ t, t ∈ H := by
  induction h with
  | won hc => obtain ⟨t, ht, -⟩ := hc; exact ⟨t, ht⟩
  | win1 x _ _ hc => obtain ⟨t, ht, -⟩ := hc; exact ⟨t, ht⟩
  | move x _ _ hex _ ih => obtain ⟨y, h1, h2⟩ := hex; exact ih y h1 h2

namespace Ctx

variable {hG : G.IsTree} {U A : Finset V} {r x : V}

/-- A subtree strictly inside `T(x)` under a free parent is not live. -/
lemma sub_not_live (c : Ctx hG U A r x) {w : V} (hwU : w ∈ U) (hwA : w ∉ A) (hwr : r ≠ w)
    (hpw : par hG r w ∉ A) (hsub : T hG r w ⊆ T hG r x) (hxw : x ∉ T hG r w) :
    ¬ MB (res (P4 G) (U ∩ T hG r w)) (insert w (A ∩ T hG r w)) (univ \ (U ∩ T hG r w)) := by
  intro h
  refine not_live c.hxmin ?_ ⟨hwU, hwA, Ne.symm hwr, ?_⟩
  · rw [Bv_free hpw]
    refine card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨x, mem_Bv c.xU c.xr, ?_⟩)
    · intro v hv
      exact c.Bx_sub (mem_inter.2 ⟨(mem_inter.1 hv).1, hsub (mem_inter.1 hv).2⟩)
    · exact fun h => hxw (mem_inter.1 h).2
  · rw [Bv_free hpw, ← inter_assoc, inter_eq_left.2 c.hAU]; exact h

lemma nB {U : Finset V} {z y v : V} (hv : v ∈ U) (hz : v ≠ z) (hy : v ≠ y) :
    v ∉ insert z (insert y (univ \ U)) := by simp [hz, hy, hv]

/-- **A useful child other than `c0`.** -/
theorem c2_other (c : Ctx hG U A r x) (hp : par hG r x ∉ A) {c0 y b : V} (hxc0 : G.Adj x c0)
    (hc0p : c0 ≠ par hG r x) (hc0A : c0 ∉ A) (hc0U : c0 ∈ U) (hyU : y ∈ U)
    (hyA : y ∉ insert x A) (hyT : y ∈ T hG r c0) (hyc0 : y ≠ c0) (hbU : b ∈ U) (hxb : G.Adj x b)
    (hbp : b ≠ par hG r x) (hbA : b ∉ A) (hbc : b ≠ c0)
    (hu : (∃ g ∈ U, G.Adj b g ∧ g ≠ x ∧ g ∈ A) ∨
      ∃ g1 ∈ U, ∃ g2 ∈ U, G.Adj b g1 ∧ G.Adj b g2 ∧ g1 ≠ x ∧ g2 ≠ x ∧ g1 ≠ g2) :
    SW (res (P4 G) U) (insert x A) (insert y (univ \ U)) := by
  set p := par hG r x with hp_def
  have hxp : G.Adj x p := (par_spec hG c.xr).1
  have hpU : p ∈ U := c.par_mem c.xU c.xr
  have hpT : p ∉ T hG r x := c.par_not_T
  have hTc0 := c.child_T hxc0 (.inr hc0p)
  have hTb := c.child_T hxb (.inr hbp)
  have hdis : Disjoint (side G x b) (side G x c0) := side_nbr_disj hG hxb hxc0 hbc
  have hbT : side G x b ⊆ T hG r x := hTb ▸ c.child_sub hxb hbp
  have hc0T : side G x c0 ⊆ T hG r x := hTc0 ▸ c.child_sub hxc0 hc0p
  have hyc : y ∈ side G x c0 := hTc0 ▸ hyT
  have hgs : ∀ g, G.Adj b g → g ≠ x → g ∈ side G x b := fun g hbg hgx =>
    (side_adj hbg (by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxb.ne h1.symm
      · exact hgx h2)).1 (self_mem_side x b)
  have hby : b ≠ y := fun e => disjoint_left.1 hdis (self_mem_side x b) (e ▸ hyc)
  have hpb : p ≠ b := fun e => hpT (e ▸ hbT (self_mem_side x b))
  have hpc0 : p ≠ c0 := fun e => hpT (e ▸ hc0T (self_mem_side x c0))
  have hpy : p ≠ y := fun e => hpT (e ▸ hc0T hyc)
  have hc0y : c0 ≠ y := Ne.symm hyc0
  set A2 := insert b (insert x A)
  have hA2 : ∀ v, v ≠ b → v ≠ x → v ∉ A → v ∉ A2 := fun v h1 h2 h3 => by simp [A2, h1, h2, h3]
  have cpl : ∀ u g (K : Finset V), (u = p ∨ u = c0) → g ∈ U → G.Adj b g → g ≠ x → u ∈ K →
      g ∈ K → A2 ⊆ K → Complete (res (P4 G) U) K := by
    intro u g K hu' hgU hbg hgx huK hgK hK
    have hux : G.Adj u x := by rcases hu' with rfl | rfl; exacts [hxp.symm, hxc0.symm]
    have hub : u ≠ b := by rcases hu' with rfl | rfl; exacts [hpb, Ne.symm hbc]
    have huU : u ∈ U := by rcases hu' with rfl | rfl; exacts [hpU, hc0U]
    exact complete_of (P4_mem hG hux hxb hbg hub (Ne.symm hgx)) (quad_sub huU c.xU hbU hgU)
      (quad_sub huK (hK (by simp [A2])) (hK (by simp [A2])) hgK)
  have gfacts : ∀ g, G.Adj b g → g ≠ x → g ≠ p ∧ g ≠ c0 ∧ g ≠ y ∧ g ≠ b := fun g hbg hgx => by
    have h := hgs g hbg hgx
    refine ⟨fun e => hpT (by rw [← e]; exact hbT h),
      fun e => disjoint_left.1 hdis h (by rw [e]; exact self_mem_side x c0),
      fun e => disjoint_left.1 hdis h (by rw [e]; exact hyc), hbg.ne.symm⟩
  -- the useful structure, with marked or free children
  have hm : (∃ g ∈ U, G.Adj b g ∧ g ≠ x ∧ g ∈ A) ∨
      ∃ g1 ∈ U, ∃ g2 ∈ U, G.Adj b g1 ∧ G.Adj b g2 ∧ g1 ≠ x ∧ g2 ≠ x ∧ g1 ≠ g2 ∧ g1 ∉ A ∧
        g2 ∉ A := by
    rcases hu with h | ⟨g1, h1, g2, h2, hb1, hb2, h1x, h2x, h12⟩
    · exact .inl h
    by_cases hg1 : g1 ∈ A
    · exact .inl ⟨g1, h1, hb1, h1x, hg1⟩
    by_cases hg2 : g2 ∈ A
    · exact .inl ⟨g2, h2, hb2, h2x, hg2⟩
    exact .inr ⟨g1, h1, g2, h2, hb1, hb2, h1x, h2x, h12, hg1, hg2⟩
  have hpA2 : p ∉ A2 := hA2 p hpb (fun e => hxp.ne e.symm) hp
  have hc0A2 : c0 ∉ A2 := hA2 c0 (Ne.symm hbc) hxc0.ne.symm hc0A
  have hQ : ∀ z, z ∉ A2 → Quick (res (P4 G) U) A2 (insert z (insert y (univ \ U))) := by
    intro z hz
    rcases hm with ⟨g, hgU, hbg, hgx, hgA⟩ | ⟨g1, h1U, g2, h2U, hb1, hb2, h1x, h2x, h12, hg1, hg2⟩
    · have hgK : ∀ K, A2 ⊆ K → g ∈ K := fun K hK => hK (by simp [A2, hgA])
      by_cases hzp : z = p
      · refine .inr (.inl ⟨c0, hc0A2, nB hc0U (hzp ▸ Ne.symm hpc0) hc0y, ?_⟩)
        exact cpl c0 g _ (.inr rfl) hgU hbg hgx (mem_insert_self _ _)
          (hgK _ (subset_insert _ _)) (subset_insert _ _)
      · refine .inr (.inl ⟨p, hpA2, nB hpU (Ne.symm hzp) hpy, ?_⟩)
        exact cpl p g _ (.inl rfl) hgU hbg hgx (mem_insert_self _ _)
          (hgK _ (subset_insert _ _)) (subset_insert _ _)
    · obtain ⟨g1p, g1c, g1y, g1b⟩ := gfacts g1 hb1 h1x
      obtain ⟨g2p, g2c, g2y, g2b⟩ := gfacts g2 hb2 h2x
      have hg1A2 : g1 ∉ A2 := hA2 g1 g1b h1x hg1
      have hg2A2 : g2 ∉ A2 := hA2 g2 g2b h2x hg2
      have K1 : ∀ u v (K : Finset V), K = insert u (insert v A2) → u ∈ K ∧ v ∈ K ∧ A2 ⊆ K :=
        fun u v K hK => by subst hK; exact ⟨mem_insert_self _ _,
          mem_insert_of_mem (mem_insert_self _ _), (subset_insert _ _).trans (subset_insert _ _)⟩
      by_cases hzp : z = p
      · subst hzp
        refine quick_of_two (p := c0) (q := g1) (d := g2) hc0A2 (nB hc0U (Ne.symm hpc0) hc0y)
          (nB h1U g1p g1y) (nB h2U g2p g2y) g1c g2c h12 ?_ ?_
        · obtain ⟨k1, k2, k3⟩ := K1 g1 c0 _ rfl
          exact cpl c0 g1 _ (.inr rfl) h1U hb1 h1x k2 k1 k3
        · obtain ⟨k1, k2, k3⟩ := K1 g2 c0 _ rfl
          exact cpl c0 g2 _ (.inr rfl) h2U hb2 h2x k2 k1 k3
      by_cases hz1 : z = g1
      · subst hz1
        refine quick_of_two (p := g2) (q := p) (d := c0) hg2A2 (nB h2U (Ne.symm h12) g2y)
          (nB hpU (Ne.symm g1p) hpy) (nB hc0U (Ne.symm g1c) hc0y) (Ne.symm g2p) (Ne.symm g2c)
          hpc0 ?_ ?_
        · obtain ⟨k1, k2, k3⟩ := K1 p g2 _ rfl
          exact cpl p g2 _ (.inl rfl) h2U hb2 h2x k1 k2 k3
        · obtain ⟨k1, k2, k3⟩ := K1 c0 g2 _ rfl
          exact cpl c0 g2 _ (.inr rfl) h2U hb2 h2x k1 k2 k3
      by_cases hz2 : z = g2
      · subst hz2
        refine quick_of_two (p := g1) (q := p) (d := c0) hg1A2 (nB h1U h12 g1y)
          (nB hpU (Ne.symm g2p) hpy) (nB hc0U (Ne.symm g2c) hc0y) (Ne.symm g1p) (Ne.symm g1c)
          hpc0 ?_ ?_
        · obtain ⟨k1, k2, k3⟩ := K1 p g1 _ rfl
          exact cpl p g1 _ (.inl rfl) h1U hb1 h1x k1 k2 k3
        · obtain ⟨k1, k2, k3⟩ := K1 c0 g1 _ rfl
          exact cpl c0 g1 _ (.inr rfl) h1U hb1 h1x k1 k2 k3
      refine quick_of_two (p := p) (q := g1) (d := g2) hpA2 (nB hpU (Ne.symm hzp) hpy)
        (nB h1U (Ne.symm hz1) g1y) (nB h2U (Ne.symm hz2) g2y) g1p g2p h12 ?_ ?_
      · obtain ⟨k1, k2, k3⟩ := K1 g1 p _ rfl
        exact cpl p g1 _ (.inl rfl) h1U hb1 h1x k2 k1 k3
      · obtain ⟨k1, k2, k3⟩ := K1 g2 p _ rfl
        exact cpl p g2 _ (.inl rfl) h2U hb2 h2x k2 k1 k3
  have hyA2 : y ∉ A2 := by
    simp only [A2, mem_insert, not_or] at hyA ⊢; exact ⟨Ne.symm hby, hyA⟩
  have hpass := hQ y hyA2
  rw [insert_eq_of_mem (mem_insert_self y _)] at hpass
  exact play_quick (by simp [hxb.ne.symm, hbA]) (by simp [hby, hbU]) hpass
    (fun z hz _ => hQ z hz) (fun w => bob1 w) (fun z w => bob2 w)

end Ctx

end ConnectFourTrees
