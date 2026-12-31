import LeanProofs.ConnectFourTrees.Board

/-!
# The adjacent marks lemma

Report, section "The adjacent marks lemma". On a connected board `U` where Alice's marks `A`
win the Maker-Breaker game but the position is not quick, an edge of marks yields a path
`b'-a'-f-g`: `a'` is the centre of the marked star, `f` a free neighbour of `a'` whose only other
neighbour on the board is the free vertex `g`, and the side of `fg` containing `g` wins with `g`
added as a mark.

This file proves the one-sided core: if the marked neighbours of a marked `a'` are leaves of the
board, some arm `f-g` at `a'` has a winning `g` side. Otherwise Breaker pairs `f` with `g` in every
arm and defends each `g` side with `g` given to Maker (`defence`).
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Not quick, unfolded: no one-move win. -/
lemma nq_win1 {U A : Finset V} (hq : ¬ Quick (res (P4 G) U) A (univ \ U)) {x : V} (hxU : x ∈ U)
    (hxA : x ∉ A) {t : Finset V} (ht : t ∈ P4 G) (htU : t ⊆ U) (htA : t ⊆ insert x A) : False :=
  hq (.inr (.inl ⟨x, hxA, by simp [hxU], complete_of ht htU htA⟩))

/-- Not quick, unfolded: no fork. -/
lemma nq_fork {U A : Finset V} (hq : ¬ Quick (res (P4 G) U) A (univ \ U)) {x p q : V}
    (hxU : x ∈ U) (hxA : x ∉ A) (hpU : p ∈ U) (hpA : p ∉ A) (hqU : q ∈ U) (hqA : q ∉ A)
    (hxp : p ≠ x) (hxq : q ≠ x) (hpq : p ≠ q) {t1 t2 : Finset V} (h1 : t1 ∈ P4 G) (h1U : t1 ⊆ U)
    (h1A : t1 ⊆ insert p (insert x A)) (h2 : t2 ∈ P4 G) (h2U : t2 ⊆ U)
    (h2A : t2 ⊆ insert q (insert x A)) : False :=
  hq (.inr (.inr ⟨x, p, q, hxA, by simp [hxU], by simp [hxp, hpA], by simp [hpU],
    by simp [hxq, hqA], by simp [hqU], hpq, complete_of h1 h1U h1A, complete_of h2 h2U h2A⟩))

lemma quad_sub {U : Finset V} {a b c d : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) :
    ({a, b, c, d} : Finset V) ⊆ U := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

/-- An arm at a marked `a'` next to a marked `b'`: the free neighbour `f` has at most one other
neighbour on the board, and it is free. -/
lemma arm_fact (hG : G.IsTree) {U A : Finset V} (hAU : A ⊆ U)
    (hq : ¬ Quick (res (P4 G) U) A (univ \ U)) {a' b' : V} (ha' : a' ∈ A) (hb' : b' ∈ A)
    (hab : G.Adj a' b') {f : V} (hfU : f ∈ U) (hfA : f ∉ A) (haf : G.Adj a' f) :
    (∀ g ∈ U, G.Adj f g → g ≠ a' → g ∉ A) ∧
    ∀ g1 ∈ U, G.Adj f g1 → g1 ≠ a' → ∀ g2 ∈ U, G.Adj f g2 → g2 ≠ a' → g2 = g1 := by
  have hb'f : b' ≠ f := fun e => hfA (e ▸ hb')
  have hT : ∀ g, G.Adj f g → g ≠ a' → ({b', a', f, g} : Finset V) ∈ P4 G :=
    fun g hfg hga => P4_mem hG hab.symm haf hfg hb'f hga.symm
  have hTU : ∀ g ∈ U, ({b', a', f, g} : Finset V) ⊆ U := fun g hg =>
    quad_sub (hAU hb') (hAU ha') hfU hg
  have free : ∀ g ∈ U, G.Adj f g → g ≠ a' → g ∉ A := by
    intro g hgU hfg hga hgA
    refine nq_win1 hq hfU hfA (hT g hfg hga) (hTU g hgU) ?_
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact mem_insert_of_mem hb'
    · exact mem_insert_of_mem ha'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem hgA
  refine ⟨free, fun g1 hg1U hfg1 hg1a g2 hg2U hfg2 hg2a => ?_⟩
  by_contra hne
  have sub : ∀ g, ({b', a', f, g} : Finset V) ⊆ insert g (insert f A) := by
    intro g v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · exact .inr (.inr hb')
    · exact .inr (.inr ha')
    · exact .inr (.inl rfl)
    · exact .inl rfl
  exact nq_fork hq hfU hfA hg1U (free g1 hg1U hfg1 hg1a) hg2U (free g2 hg2U hfg2 hg2a)
    hfg1.ne.symm hfg2.ne.symm (Ne.symm hne) (hT g1 hfg1 hg1a) (hTU g1 hg1U) (sub g1)
    (hT g2 hfg2 hg2a) (hTU g2 hg2U) (sub g2)

/-- **Star defence.** Around a mark `a'` whose marked neighbours are board leaves, if every free
neighbour `f` has at most one further neighbour `g`, free, and no such `g` side wins with `g`
added, Breaker wins: pair `f` with `g` in every arm and defend each `g` side. -/
theorem star_defence (hG : G.IsTree) {U A : Finset V} (hU : Conn G U) (hAU : A ⊆ U) {a' : V}
    (ha' : a' ∈ A) (hleaf : ∀ ℓ ∈ A, G.Adj a' ℓ → ∀ v ∈ U, G.Adj ℓ v → v = a')
    (harm : ∀ f ∈ U, f ∉ A → G.Adj a' f → (∀ g ∈ U, G.Adj f g → g ≠ a' → g ∉ A) ∧
      ∀ g1 ∈ U, G.Adj f g1 → g1 ≠ a' → ∀ g2 ∈ U, G.Adj f g2 → g2 ≠ a' → g2 = g1)
    (hcon : ∀ f g, G.Adj a' f → G.Adj f g → f ∈ U → g ∈ U → f ∉ A → g ∉ A → g ≠ a' →
      (∀ v ∈ U, G.Adj f v → v = a' ∨ v = g) →
      ¬ MB (res (P4 G) (U ∩ side G f g)) (insert g (A ∩ side G f g))
        (univ \ (U ∩ side G f g))) :
    ¬ MB (res (P4 G) U) A (univ \ U) := by
  classical
  intro hW
  -- arms with a second vertex, and the choice of that vertex
  let F2 : Finset V := U.filter fun f => f ∉ A ∧ G.Adj a' f ∧ ∃ g ∈ U, G.Adj f g ∧ g ≠ a'
  have hF2 : ∀ {f}, f ∈ F2 ↔ f ∈ U ∧ f ∉ A ∧ G.Adj a' f ∧ ∃ g ∈ U, G.Adj f g ∧ g ≠ a' := by
    intro f; simp [F2]
  have hex : ∀ f, ∃ g, f ∈ F2 → g ∈ U ∧ G.Adj f g ∧ g ≠ a' := by
    intro f
    by_cases h : f ∈ F2
    · obtain ⟨_, _, _, g, hg⟩ := hF2.1 h
      exact ⟨g, fun _ => hg⟩
    · exact ⟨f, fun h' => absurd h' h⟩
  choose gf hgf using hex
  have arm : ∀ f ∈ F2, (∀ g ∈ U, G.Adj f g → g ≠ a' → g ∉ A) ∧
      ∀ g1 ∈ U, G.Adj f g1 → g1 ≠ a' → ∀ g2 ∈ U, G.Adj f g2 → g2 ≠ a' → g2 = g1 :=
    fun f hf => harm f (hF2.1 hf).1 (hF2.1 hf).2.1 (hF2.1 hf).2.2.1
  have hgA : ∀ f ∈ F2, gf f ∉ A := fun f hf =>
    (arm f hf).1 _ (hgf f hf).1 (hgf f hf).2.1 (hgf f hf).2.2
  -- neighbours of the centre
  have hN : ∀ u ∈ U, G.Adj a' u → ∀ v ∈ U, G.Adj u v → v = a' ∨ (u ∈ F2 ∧ v = gf u) := by
    intro u huU hau v hvU huv
    by_cases huA : u ∈ A
    · exact .inl (hleaf u huA hau v hvU huv)
    by_cases hva : v = a'
    · exact .inl hva
    have huF : u ∈ F2 := hF2.2 ⟨huU, huA, hau, v, hvU, huv, hva⟩
    exact .inr ⟨huF, (arm u huF).2 _ (hgf u huF).1 (hgf u huF).2.1 (hgf u huF).2.2 v hvU huv hva⟩
  have hgF : ∀ f ∈ F2, gf f ∉ F2 := fun f hf hgf' =>
    no_triangle hG (hF2.1 hf).2.2.1 (hgf f hf).2.1 (hF2.1 hgf').2.2.1.symm
  -- branches at the centre
  have hside : ∀ f ∈ F2, ∀ v, G.Adj a' v → v ∈ side G (gf f) f := by
    intro f hf v hav
    have haf := (hF2.1 hf).2.2.1
    have hfg := (hgf f hf).2.1
    have h1 : a' ∈ side G (gf f) f := by
      refine (side_adj haf ?_).2 (self_mem_side _ _)
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hgf f hf).2.2 h1.symm
      · exact haf.ne h1
    by_cases hvf : v = f
    · rw [hvf]; exact self_mem_side _ _
    · refine (side_adj hav ?_).1 h1
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (hgf f hf).2.2 h1.symm
      · exact haf.ne h1
  have hinj : ∀ f1 ∈ F2, ∀ f2 ∈ F2, gf f1 = gf f2 → f1 = f2 := by
    intro f1 h1 f2 h2 he
    by_contra hne
    have hx : gf f1 ∈ side G a' f1 := by
      refine (side_adj (hgf f1 h1).2.1 ?_).1 (self_mem_side _ _)
      intro h; rcases Sym2.eq_iff.1 h with ⟨h3, _⟩ | ⟨_, h4⟩
      · exact (hF2.1 h1).2.2.1.ne h3.symm
      · exact (hgf f1 h1).2.2 h4
    have hy : gf f1 ∈ side G a' f2 := by
      rw [he]
      refine (side_adj (hgf f2 h2).2.1 ?_).1 (self_mem_side _ _)
      intro h; rcases Sym2.eq_iff.1 h with ⟨h3, _⟩ | ⟨_, h4⟩
      · exact (hF2.1 h2).2.2.1.ne h3.symm
      · exact (hgf f2 h2).2.2 h4
    have := side_nest hG.isAcyclic (hF2.1 h1).2.2.1.symm (hF2.1 h2).2.2.1 (Ne.symm hne) hy
    exact disjoint_left.1 (side_disjoint hG.isAcyclic (hF2.1 h1).2.2.1) hx this
  -- the mate function
  have hinvex : ∀ v, ∃ f, (∃ f' ∈ F2, gf f' = v) → f ∈ F2 ∧ gf f = v := by
    intro v
    by_cases h : ∃ f' ∈ F2, gf f' = v
    · obtain ⟨f', hf', he⟩ := h; exact ⟨f', fun _ => ⟨hf', he⟩⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose ginv hginv using hinvex
  let m : V → V := fun v => if v ∈ F2 then gf v else ginv v
  let Q : Finset V := F2 ∪ F2.image gf
  have hm_f : ∀ f ∈ F2, m f = gf f := fun f hf => if_pos hf
  have hm_g : ∀ f ∈ F2, m (gf f) = f := fun f hf => by
    show (if gf f ∈ F2 then gf (gf f) else ginv (gf f)) = f
    rw [if_neg (hgF f hf)]
    obtain ⟨h1, h2⟩ := hginv (gf f) ⟨f, hf, rfl⟩
    exact hinj _ h1 _ hf h2
  have hQ : ∀ {v}, v ∈ Q ↔ v ∈ F2 ∨ ∃ f ∈ F2, gf f = v := by intro v; simp [Q]
  -- every vertex away from the star lies in an arm's far side
  have hreg : ∀ v ∈ U, v ≠ a' → ¬ G.Adj a' v → ∃ f ∈ F2, v ∈ side G f (gf f) := by
    intro v hv hva hna
    obtain ⟨p, hap, hvp⟩ := exists_toward hG hva
    have hpU := hU.toward_mem hG (hAU ha') hv hap hvp
    have hvp' : v ≠ p := fun e => hna (e ▸ hap)
    obtain ⟨q, hpq, hvq⟩ := exists_toward hG hvp'
    have hqU := hU.toward_mem hG hpU hv hpq hvq
    rcases hN p hpU hap q hqU hpq with e | ⟨hF, e⟩
    · rw [e] at hvq
      exact absurd hvq (fun h => disjoint_left.1 (side_disjoint hG.isAcyclic hap) hvp h)
    · exact ⟨p, hF, by rw [← e]; exact hvq⟩
  have hd : DefHyp (res (P4 G) U) F2 (fun f => U ∩ side G f (gf f)) (fun f => {gf f}) Q m A := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases hQ.1 hv with hvF | ⟨f, hf, rfl⟩
      · rw [hm_f v hvF]
        exact ⟨hQ.2 (.inr ⟨v, hvF, rfl⟩), hm_g v hvF, (hgf v hvF).2.1.ne.symm⟩
      · rw [hm_g f hf, hm_f f hf]
        exact ⟨hQ.2 (.inl hf), rfl, (hgf f hf).2.1.ne⟩
    · intro f hf
      rw [Finset.singleton_subset_iff]
      exact hQ.2 (.inr ⟨f, hf, rfl⟩)
    · intro f hf
      rw [Finset.singleton_subset_iff]
      exact Finset.mem_inter.2 ⟨(hgf f hf).1, self_mem_side _ _⟩
    · intro f hf v hv
      obtain ⟨hvX, hvQ⟩ := Finset.mem_inter.1 hv
      have hvs := (Finset.mem_inter.1 hvX).2
      rw [Finset.mem_singleton]
      rcases hQ.1 hvQ with hvF | ⟨f', hf', rfl⟩
      · exact absurd (hside f hf v (hF2.1 hvF).2.2.1)
          ((side_iff_not hG (hgf f hf).2.1 v).1 hvs)
      · by_contra hne
        have hff : f' ≠ f := fun e => hne (by rw [e])
        have h1 := hside f hf f' (hF2.1 hf').2.2.1
        have h2 : gf f' ∈ side G (gf f) f := by
          refine (side_adj (hgf f' hf').2.1 ?_).1 h1
          intro h; rcases Sym2.eq_iff.1 h with ⟨h3, _⟩ | ⟨h3, _⟩
          · exact hgF f hf (h3 ▸ hf')
          · exact hff h3
        exact (side_iff_not hG (hgf f hf).2.1 _).1 hvs h2
    · intro f hf f' hf' hne v hv
      exfalso
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
      have hv1 := (Finset.mem_inter.1 h1).2
      have hv2 := (Finset.mem_inter.1 h2).2
      have haf := (hF2.1 hf).2.2.1
      have haf' := (hF2.1 hf').2.2.1
      have s1 := side_nest hG.isAcyclic haf' (hgf f' hf').2.1 (hgf f' hf').2.2
      have s2 := side_nest hG.isAcyclic haf.symm haf' (Ne.symm hne)
      have s3 := side_nest hG.isAcyclic (hgf f hf).2.1.symm haf.symm (hgf f hf).2.2.symm
      exact (side_iff_not hG (hgf f hf).2.1 v).1 hv1 (s3 (s2 (s1 hv2)))
    · intro t ht
      obtain ⟨htP, htU⟩ := mem_res.1 ht
      by_cases hp : ∃ u ∈ F2, u ∈ t ∧ gf u ∈ t
      · obtain ⟨u, hu, h1, h2⟩ := hp
        exact .inl ⟨u, hQ.2 (.inl hu), h1, by rw [hm_f u hu]; exact h2⟩
      right
      push Not at hp
      obtain ⟨p1, p2, p3, p4, h12, h23, h34, h13, h24, h14, rfl⟩ := mem_P4.1 htP
      have m1 : p1 ∈ U := htU (by simp)
      have m2 : p2 ∈ U := htU (by simp)
      have m3 : p3 ∈ U := htU (by simp)
      have m4 : p4 ∈ U := htU (by simp)
      have pf : ∀ u ∈ ({p1, p2, p3, p4} : Finset V), ∀ v ∈ ({p1, p2, p3, p4} : Finset V),
          u ∈ U → G.Adj a' u → v ∈ U → G.Adj u v → v = a' := by
        intro u hu v hv huU hau hvU huv
        rcases hN u huU hau v hvU huv with e | ⟨hF, e⟩
        · exact e
        · exact absurd (e ▸ hv) (hp u hF hu)
      have i2 : ¬ G.Adj a' p2 := fun h =>
        h13 ((pf p2 (by simp) p1 (by simp) m2 h m1 h12.symm).trans
          (pf p2 (by simp) p3 (by simp) m2 h m3 h23).symm)
      have i3 : ¬ G.Adj a' p3 := fun h =>
        h24 ((pf p3 (by simp) p2 (by simp) m3 h m2 h23.symm).trans
          (pf p3 (by simp) p4 (by simp) m3 h m4 h34).symm)
      have e1 : ¬ G.Adj a' p1 := fun h => by
        have e := pf p1 (by simp) p2 (by simp) m1 h m2 h12
        exact i3 (by rw [← e]; exact h23)
      have e4 : ¬ G.Adj a' p4 := fun h => by
        have e := pf p4 (by simp) p3 (by simp) m4 h m3 h34.symm
        exact i2 (by rw [← e]; exact h23.symm)
      have n1 : p1 ≠ a' := fun e => i2 (by rw [← e]; exact h12)
      obtain ⟨f, hf, hp1⟩ := hreg p1 m1 n1 e1
      refine ⟨f, hf, fun v hv => Finset.mem_inter.2 ⟨htU hv, ?_⟩⟩
      by_contra hvs
      have hv' : v ∈ side G (gf f) f := by
        rw [side_iff_not hG (hgf f hf).2.1.symm]; exact hvs
      obtain ⟨hft, _⟩ := P4_cross hG (hgf f hf).2.1 htP (by simp : p1 ∈ _) hv hp1 hv'
      have haf := (hF2.1 hf).2.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hft
      rcases hft with e | e | e | e <;> rw [e] at haf
      · exact e1 haf
      · exact i2 haf
      · exact i3 haf
      · exact e4 haf
  have hinit : DefInv (res (P4 G) U) F2 (fun f => U ∩ side G f (gf f)) (fun f => {gf f}) Q m A A
      (univ \ U) := by
    refine ⟨subset_rfl, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hv'
      exact (Finset.mem_sdiff.1 hv').2 (hAU hv)
    · intro v hvQ hvA
      exfalso
      rcases hQ.1 hvQ with hvF | ⟨f, hf, rfl⟩
      · exact (hF2.1 hvF).2.1 hvA
      · exact hgA f hf hvA
    · intro f hf hc
      have harm : ∀ v ∈ U, G.Adj f v → v = a' ∨ v = gf f := by
        intro v hv hfv
        by_cases hva : v = a'
        · exact .inl hva
        · exact .inr ((arm f hf).2 _ (hgf f hf).1 (hgf f hf).2.1 (hgf f hf).2.2 v hv hfv hva)
      refine hcon f (gf f) (hF2.1 hf).2.2.1 (hgf f hf).2.1 (hF2.1 hf).1 (hgf f hf).1
        (hF2.1 hf).2.1 (hgA f hf) (hgf f hf).2.2 harm ?_
      have hsub : U ∩ side G f (gf f) ⊆ U := Finset.inter_subset_left
      have hc' := hc
      simp only [RegLose] at hc'
      rw [res_res hsub] at hc
      have hdA : Disjoint A (univ \ U) := by
        rw [Finset.disjoint_left]; intro v hv hv'; exact (Finset.mem_sdiff.1 hv').2 (hAU hv)
      refine hc.mono (regDisj ?_ hdA) _ _ ?_ ?_ ?_
      · rw [Finset.singleton_subset_iff]
        exact Finset.mem_inter.2 ⟨(hgf f hf).1, self_mem_side _ _⟩
      · rw [Finset.disjoint_left]
        intro v hv hv'
        rw [Finset.mem_sdiff] at hv'
        apply hv'.2
        rw [Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · exact Finset.mem_inter.2 ⟨(hgf f hf).1, self_mem_side _ _⟩
        · exact Finset.mem_inter.2 ⟨hAU (Finset.mem_inter.1 hv).1, (Finset.mem_inter.1 hv).2⟩
      · intro v hv
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter,
          Finset.mem_insert] at hv ⊢
        rcases hv with h | ⟨h1, _, h3⟩
        · exact .inl h
        · exact .inr ⟨h1, h3⟩
      · exact Finset.subset_union_right
  exact defence hd hinit hW

/-- **Useful child** (first elementary fact of the report). On a winning board around a mark `v`
whose marked neighbours are board leaves and whose child-to-grandchild free edges all have
losing bonuses, some free neighbour `f` of `v` has a marked further neighbour or two further
neighbours. -/
theorem useful_child (hG : G.IsTree) {Z M : Finset V} (hZ : Conn G Z) (hMZ : M ⊆ Z)
    (hW : MB (res (P4 G) Z) M (univ \ Z)) {v : V} (hv : v ∈ M)
    (hleaf : ∀ ℓ ∈ M, G.Adj v ℓ → ∀ w ∈ Z, G.Adj ℓ w → w = v)
    (hbon : ∀ f g, G.Adj v f → G.Adj f g → f ∈ Z → g ∈ Z → f ∉ M → g ∉ M → g ≠ v →
      ¬ MB (res (P4 G) (Z ∩ side G f g)) (insert g (M ∩ side G f g))
        (univ \ (Z ∩ side G f g))) :
    ∃ f ∈ Z, f ∉ M ∧ G.Adj v f ∧ ((∃ g ∈ Z, G.Adj f g ∧ g ≠ v ∧ g ∈ M) ∨
      ∃ g1 ∈ Z, ∃ g2 ∈ Z, G.Adj f g1 ∧ G.Adj f g2 ∧ g1 ≠ v ∧ g2 ≠ v ∧ g1 ≠ g2) := by
  by_contra hcon
  refine star_defence hG hZ hMZ hv hleaf (fun f hfZ hfM hvf => ⟨fun g hg hfg hgv hgM =>
    hcon ⟨f, hfZ, hfM, hvf, .inl ⟨g, hg, hfg, hgv, hgM⟩⟩, fun g1 h1 hf1 hv1 g2 h2 hf2 hv2 => ?_⟩)
    (fun f g hvf hfg hfZ hgZ hfM hgM hgv _ => hbon f g hvf hfg hfZ hgZ hfM hgM hgv) hW
  by_contra hne
  exact hcon ⟨f, hfZ, hfM, hvf, .inr ⟨g1, h1, g2, h2, hf1, hf2, hv1, hv2, fun e => hne e.symm⟩⟩

/-- The one-sided core of the adjacent marks lemma. -/
theorem one_sided (hG : G.IsTree) {U A : Finset V} (hU : Conn G U) (hAU : A ⊆ U)
    (hW : MB (res (P4 G) U) A (univ \ U)) (hq : ¬ Quick (res (P4 G) U) A (univ \ U))
    {a' b' : V} (ha' : a' ∈ A) (hb' : b' ∈ A) (hab : G.Adj a' b')
    (hleaf : ∀ ℓ ∈ A, G.Adj a' ℓ → ∀ v ∈ U, G.Adj ℓ v → v = a') :
    ∃ f g, G.Adj a' f ∧ G.Adj f g ∧ f ∈ U ∧ g ∈ U ∧ f ∉ A ∧ g ∉ A ∧ g ≠ a' ∧
      (∀ v ∈ U, G.Adj f v → v = a' ∨ v = g) ∧
      MB (res (P4 G) (U ∩ side G f g)) (insert g (A ∩ side G f g))
        (univ \ (U ∩ side G f g)) := by
  by_contra hcon
  push Not at hcon
  exact star_defence hG hU hAU ha' hleaf
    (fun f hfU hfA haf => arm_fact hG hAU hq ha' hb' hab hfU hfA haf) hcon hW

/-- A marked vertex with two marked neighbours: its marked neighbours are leaves of the board. -/
lemma centre_leaf (hG : G.IsTree) {U A : Finset V} (hAU : A ⊆ U)
    (hq : ¬ Quick (res (P4 G) U) A (univ \ U)) {c b1 b2 : V} (hc : c ∈ A) (h1 : b1 ∈ A)
    (h2 : b2 ∈ A) (hc1 : G.Adj c b1) (hc2 : G.Adj c b2) (h12 : b1 ≠ b2) :
    ∀ ℓ ∈ A, G.Adj c ℓ → ∀ v ∈ U, G.Adj ℓ v → v = c := by
  intro ℓ hℓ hcℓ v hv hℓv
  by_contra hvc
  obtain ⟨m, hmA, hcm, hmℓ⟩ : ∃ m ∈ A, G.Adj c m ∧ m ≠ ℓ := by
    by_cases h : ℓ = b1
    · subst h; exact ⟨b2, h2, hc2, Ne.symm h12⟩
    · exact ⟨b1, h1, hc1, Ne.symm h⟩
  have ht := P4_mem hG hℓv.symm hcℓ.symm hcm hvc (Ne.symm hmℓ)
  have htU := quad_sub hv (hAU hℓ) (hAU hc) (hAU hmA)
  by_cases hvA : v ∈ A
  · exact hq (.inl (complete_of ht htU (quad_sub hvA hℓ hc hmA)))
  · exact nq_win1 hq hv hvA ht htU (quad_sub (mem_insert_self _ _) (mem_insert_of_mem hℓ)
      (mem_insert_of_mem hc) (mem_insert_of_mem hmA))

/-- A marked edge `ab` with free exits `f` at `a` and `e` at `b`, `b` the only marked neighbour of
`a`: then `f` is the only other neighbour of `a`, and `f` has no neighbour but `a`. -/
lemma edge_side (hG : G.IsTree) {U A : Finset V} (hAU : A ⊆ U)
    (hq : ¬ Quick (res (P4 G) U) A (univ \ U)) {a b e f : V} (ha : a ∈ A) (hb : b ∈ A)
    (hab : G.Adj a b) (honly : ∀ c ∈ A, G.Adj a c → c = b) (hfU : f ∈ U) (hfA : f ∉ A)
    (haf : G.Adj a f) (hfb : f ≠ b) (heU : e ∈ U) (heA : e ∉ A) (hbe : G.Adj b e)
    (hea : e ≠ a) :
    (∀ v ∈ U, G.Adj a v → v = b ∨ v = f) ∧ ∀ v ∈ U, G.Adj f v → v = a := by
  have hfe : f ≠ e := by
    rintro rfl; exact no_triangle hG hab hbe haf.symm
  have hT : ({e, b, a, f} : Finset V) ∈ P4 G := P4_mem hG hbe.symm hab.symm haf hea (Ne.symm hfb)
  have hTU := quad_sub heU (hAU hb) (hAU ha) hfU
  refine ⟨fun v hv hav => ?_, fun g hg hfg => ?_⟩
  · by_contra hne
    push Not at hne
    have hvA : v ∉ A := fun h => hne.1 (honly v h hav)
    have hve : v ≠ e := by
      rintro rfl; exact no_triangle hG hab hbe hav.symm
    exact nq_fork hq heU heA hfU hfA hv hvA hfe hve (Ne.symm hne.2) hT hTU
      (quad_sub (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem hb))
        (mem_insert_of_mem (mem_insert_of_mem ha)) (mem_insert_self _ _))
      (P4_mem hG hbe.symm hab.symm hav hea (Ne.symm hne.1)) (quad_sub heU (hAU hb) (hAU ha) hv)
      (quad_sub (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem hb))
        (mem_insert_of_mem (mem_insert_of_mem ha)) (mem_insert_self _ _))
  · by_contra hga
    have hag : a ≠ g := Ne.symm hga
    have hT2 : ({b, a, f, g} : Finset V) ∈ P4 G := P4_mem hG hab.symm haf hfg (Ne.symm hfb) hag
    have hT2U := quad_sub (hAU hb) (hAU ha) hfU hg
    by_cases hgA : g ∈ A
    · exact nq_win1 hq hfU hfA hT2 hT2U (quad_sub (mem_insert_of_mem hb) (mem_insert_of_mem ha)
        (mem_insert_self _ _) (mem_insert_of_mem hgA))
    have heg : e ≠ g := by
      rintro rfl; exact no_square hG hab.symm haf hfg hbe.symm (Ne.symm hfb) hag
    exact nq_fork hq hfU hfA heU heA hg hgA (Ne.symm hfe) hfg.ne.symm heg hT hTU
      (quad_sub (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem hb))
        (mem_insert_of_mem (mem_insert_of_mem ha)) (mem_insert_of_mem (mem_insert_self _ _)))
      hT2 hT2U
      (quad_sub (mem_insert_of_mem (mem_insert_of_mem hb)) (mem_insert_of_mem (mem_insert_of_mem ha))
        (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _))

/-- **The adjacent marks lemma.** On a connected board where the marks win the Maker-Breaker game
and the position is not quick, a marked edge `ab` yields a path `b'-a'-f-g` with `{a', b'} = {a, b}`:
`f` free with only the neighbours `a'` and `g`, `g` free, and the `g` side of `fg` winning with `g`
added as a mark. -/
theorem adjacent_marks (hG : G.IsTree) {U A : Finset V} (hU : Conn G U) (hAU : A ⊆ U)
    (hW : MB (res (P4 G) U) A (univ \ U)) (hq : ¬ Quick (res (P4 G) U) A (univ \ U))
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : G.Adj a b) :
    ∃ a' b' f g, ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
      G.Adj a' f ∧ G.Adj f g ∧ f ∈ U ∧ g ∈ U ∧ f ∉ A ∧ g ∉ A ∧ g ≠ a' ∧
      (∀ v ∈ U, G.Adj f v → v = a' ∨ v = g) ∧
      MB (res (P4 G) (U ∩ side G f g)) (insert g (A ∩ side G f g))
        (univ \ (U ∩ side G f g)) := by
  classical
  by_cases h1 : ∃ c ∈ A, G.Adj a c ∧ c ≠ b
  · obtain ⟨c, hc, hac, hcb⟩ := h1
    obtain ⟨f, g, h⟩ := one_sided hG hU hAU hW hq ha hb hab
      (centre_leaf hG hAU hq ha hb hc hab hac (Ne.symm hcb))
    exact ⟨a, b, f, g, .inl ⟨rfl, rfl⟩, h⟩
  by_cases h2 : ∃ c ∈ A, G.Adj b c ∧ c ≠ a
  · obtain ⟨c, hc, hbc, hca⟩ := h2
    obtain ⟨f, g, h⟩ := one_sided hG hU hAU hW hq hb ha hab.symm
      (centre_leaf hG hAU hq hb ha hc hab.symm hbc (Ne.symm hca))
    exact ⟨b, a, f, g, .inr ⟨rfl, rfl⟩, h⟩
  push Not at h1 h2
  by_cases h3 : ∀ v ∈ U, G.Adj b v → v = a
  · obtain ⟨f, g, h⟩ := one_sided hG hU hAU hW hq ha hb hab fun ℓ hℓ haℓ v hv hℓv => by
      obtain rfl := h1 ℓ hℓ haℓ; exact h3 v hv hℓv
    exact ⟨a, b, f, g, .inl ⟨rfl, rfl⟩, h⟩
  by_cases h4 : ∀ v ∈ U, G.Adj a v → v = b
  · obtain ⟨f, g, h⟩ := one_sided hG hU hAU hW hq hb ha hab.symm fun ℓ hℓ hbℓ v hv hℓv => by
      obtain rfl := h2 ℓ hℓ hbℓ; exact h4 v hv hℓv
    exact ⟨b, a, f, g, .inr ⟨rfl, rfl⟩, h⟩
  -- Case E: free exits at both ends force the board to be the path `e-b-a-f`, a loss.
  exfalso
  push Not at h3 h4
  obtain ⟨e, heU, hbe, hea⟩ := h3
  obtain ⟨f, hfU, haf, hfb⟩ := h4
  have heA : e ∉ A := fun h => hea (h2 e h hbe)
  have hfA : f ∉ A := fun h => hfb (h1 f h haf)
  obtain ⟨hA1, hF1⟩ := edge_side hG hAU hq ha hb hab h1 hfU hfA haf hfb heU heA hbe hea
  obtain ⟨hB1, hE1⟩ := edge_side hG hAU hq hb ha hab.symm h2 heU heA hbe hea hfU hfA haf hfb
  have hUS : U ⊆ {e, b, a, f} := by
    refine hU.closed hG (s0 := a) (by simp) (quad_sub heU (hAU hb) (hAU ha) hfU) ?_
    intro s hs v hv hsv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · exact .inr (.inl (hE1 v hv hsv))
    · rcases hB1 v hv hsv with h | h <;> simp [h]
    · rcases hA1 v hv hsv with h | h <;> simp [h]
    · exact .inr (.inr (.inl (hF1 v hv hsv)))
  have hAab : ∀ v ∈ A, v = a ∨ v = b := by
    intro v hv
    have := hUS (hAU hv)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd hv heA
    · exact .inr rfl
    · exact .inl rfl
    · exact absurd hv hfA
  have small : ∀ x t, t ∈ P4 G → t ⊆ insert x A → False := by
    intro x t ht htA
    have hsub : t ⊆ {x, a, b} := by
      intro v hv
      rcases Finset.mem_insert.1 (htA hv) with h | h
      · simp [h]
      · rcases hAab v h with h' | h' <;> simp [h']
    have := (Finset.card_le_card hsub).trans Finset.card_le_three
    rw [P4_card ht] at this
    omega
  generalize hBd : (univ \ U : Finset V) = B at hW
  cases hW with
  | won hc =>
    obtain ⟨t, ht, htA⟩ := hc
    exact small a t (mem_res.1 ht).1 (htA.trans (subset_insert _ _))
  | win1 x _ _ hc =>
    obtain ⟨t, ht, htA⟩ := hc
    exact small x t (mem_res.1 ht).1 htA
  | move x hxA hxB _ hall =>
    subst hBd
    have hxU : x ∈ U := by simpa using hxB
    have hx := hUS hxU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have key : ∀ y, y ∈ U → y ∉ insert x A → (∀ v ∈ U, v ∈ insert x A ∨ v = y) → False := by
      intro y hyU hyA hcov
      refine not_MB_of_full (fun v => ?_) (fun ⟨t, ht, htA⟩ => small x t (mem_res.1 ht).1 htA)
        (hall y hyA (by simpa using hyU))
      by_cases hv : v ∈ U
      · rcases hcov v hv with h | h
        · exact .inl h
        · exact .inr (h ▸ mem_insert_self _ _)
      · exact .inr (mem_insert_of_mem (by simpa using hv))
    have cov : ∀ v ∈ U, v = e ∨ v ∈ A ∨ v = f := by
      intro v hv
      have := hUS hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl hb)
      · exact .inr (.inl ha)
      · exact .inr (.inr rfl)
    have hef : e ≠ f := by
      rintro rfl; exact no_triangle hG hab hbe haf.symm
    rcases hx with rfl | rfl | rfl | rfl
    · refine key f hfU (by simp [Ne.symm hef, hfA]) fun v hv => ?_
      rcases cov v hv with h | h | h
      · exact .inl (h ▸ mem_insert_self _ _)
      · exact .inl (mem_insert_of_mem h)
      · exact .inr h
    · exact hxA hb
    · exact hxA ha
    · refine key e heU (by simp [hef, heA]) fun v hv => ?_
      rcases cov v hv with h | h | h
      · exact .inr h
      · exact .inl (mem_insert_of_mem h)
      · exact .inl (h ▸ mem_insert_self _ _)

/-- **Rooted form.** If a marked root `r` has a marked neighbour and no downward free-free edge
`fg` (one whose `g` side avoids `r`) has a winning bonus, a Maker-Breaker win is quick. -/
theorem adjacent_rooted (hG : G.IsTree) {U A : Finset V} (hU : Conn G U) (hAU : A ⊆ U)
    (hW : MB (res (P4 G) U) A (univ \ U)) {r b : V} (hr : r ∈ A) (hb : b ∈ A)
    (hrb : G.Adj r b)
    (hbon : ∀ f g, G.Adj f g → f ∈ U → g ∈ U → f ∉ A → g ∉ A → r ∉ side G f g →
      ¬ MB (res (P4 G) (U ∩ side G f g)) (insert g (A ∩ side G f g))
        (univ \ (U ∩ side G f g))) :
    Quick (res (P4 G) U) A (univ \ U) := by
  by_contra hq
  obtain ⟨a', b', f, g, hab', haf, hfg, hfU, hgU, hfA, hgA, hga, -, hwin⟩ :=
    adjacent_marks hG hU hAU hW hq hr hb hrb
  refine hbon f g hfg hfU hgU hfA hgA ?_ hwin
  rw [← side_iff_not hG hfg.symm]
  have hrf : r ≠ f := fun h => hfA (h ▸ hr)
  rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine (side_adj haf.symm ?_).1 (self_mem_side g f)
    intro h; rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hrf h2
    · exact hga h2.symm
  · have hbf : a' ≠ f := fun h => hfA (h ▸ hb)
    have h1 : b' ∈ side G f a' := by
      refine (side_adj hrb.symm ?_).1 (self_mem_side f a')
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hbf h1
      · exact hrf h2
    exact side_nest hG.isAcyclic hfg.symm haf.symm (Ne.symm hga) h1

end ConnectFourTrees
