import LeanProofs.ConnectFourTrees.Rooted

/-!
# The main induction with independent marks: context and Case 1

`Ctx hG U A r x` collects the situation of the report after the opening: a connected minimal
board, the induction hypothesis, a W position with independent marks, a free root `r` with at
least two neighbours on the board, and a live `x` minimising `μ`. Alice opens at `x`.

Case 1 (the parent `a` of `x` is marked): `T(a)` with `x` added is quick by the rooted adjacent
marks lemma; `x` has a child, since otherwise a useful child of `a` would be live with smaller
`μ`; a reply at a free child of `x` is settled by `child_reply`, a reply outside `T(a)` leaves
the quick win, and any other reply lets Alice take the parent `v` of `a` with a fork.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Maker-Breaker fork. -/
theorem MB.fork' {H : Finset (Finset V)} {A B : Finset V} (x p q : V) (hxA : x ∉ A) (hxB : x ∉ B)
    (hp : p ∉ insert x A) (hpB : p ∉ B) (hq : q ∉ insert x A) (hqB : q ∉ B) (hpq : p ≠ q)
    (hcp : Complete H (insert p (insert x A))) (hcq : Complete H (insert q (insert x A))) :
    MB H A B := by
  refine .move x hxA hxB ⟨p, hp, hpB⟩ (fun y hy1 hy2 => ?_)
  by_cases hyp : y = p
  · subst hyp
    exact .win1 q hq (by simp [Finset.mem_insert, Ne.symm hpq, hqB]) hcq
  · exact .win1 p hp (by simp [Finset.mem_insert, Ne.symm hyp, hpB]) hcp

/-- The neighbour `x` of `a` is on the side of `fg` containing `a`, unless `f ∈ {x, a}`. -/
lemma side_not_of_nbr {x a f g : V} (hxa : G.Adj x a) (hfx : f ≠ x) (hfa : f ≠ a)
    (ha : a ∉ side G f g) : x ∉ side G f g := by
  intro hx; apply ha
  refine (side_adj hxa ?_).1 hx
  intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact hfx h1.symm
  · exact hfa h2.symm

/-- A neighbour `a` of `f` is not on the far side of an edge `fg` with `g ≠ a`. -/
lemma nbr_not_side (hG : G.IsTree) {a f g : V} (haf : G.Adj a f) (hfg : G.Adj f g)
    (hga : g ≠ a) : a ∉ side G f g := by
  have : a ∈ side G g f := by
    refine (side_adj haf.symm ?_).1 (self_mem_side g f)
    intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hfg.ne h1
    · exact hga h2.symm
  exact (side_iff_not hG hfg.symm a).1 this

/-- A neighbour `u ≠ a` of `v` is not on the `a` side of `va`. -/
lemma nbr_not_far (hG : G.IsTree) {u v a : V} (huv : G.Adj u v) (hva : G.Adj v a) (hua : u ≠ a) :
    u ∉ side G v a := by
  intro hu
  refine not_mem_side hG.isAcyclic hva ((side_adj huv ?_).1 hu)
  intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact huv.ne h1
  · exact hua h1

/-- The situation after the opening. -/
structure Ctx (hG : G.IsTree) (U A : Finset V) (r x : V) : Prop where
  hU : Conn G U
  hmin : Min G U
  IH : ∀ S ⊆ U, S ≠ U → Conn G S → Good G S
  hAU : A ⊆ U
  hW : MB (res (P4 G) U) A (univ \ U)
  hind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b
  hrU : r ∈ U
  hrA : r ∉ A
  hr2 : ∀ z, ∃ u ∈ U, G.Adj r u ∧ u ≠ z
  hx : Live hG U A r x
  hxmin : ∀ w, Live hG U A r w → mu hG U A r x ≤ mu hG U A r w

namespace Ctx

variable {hG : G.IsTree} {U A : Finset V} {r x : V}

lemma xU (c : Ctx hG U A r x) : x ∈ U := c.hx.1
lemma xA (c : Ctx hG U A r x) : x ∉ A := c.hx.2.1
lemma xr (c : Ctx hG U A r x) : r ≠ x := Ne.symm c.hx.2.2.1

lemma par_adj (c : Ctx hG U A r x) {v : V} (hv : r ≠ v) : G.Adj v (par hG r v) :=
  (par_spec hG hv).1

lemma par_mem (c : Ctx hG U A r x) {v : V} (hvU : v ∈ U) (hv : r ≠ v) : par hG r v ∈ U :=
  c.hU.toward_mem hG hvU c.hrU (par_spec hG hv).1 (par_spec hG hv).2

lemma bob0 (c : Ctx hG U A r x) (y : V) : ¬ Complete (res (P4 G) U) (insert y (univ \ U)) :=
  bob_small res_P4' (by rw [show (univ \ U) ∩ U = ∅ by ext; simp]; simp) y

lemma Bx_sub (c : Ctx hG U A r x) : U ∩ T hG r x ⊆ Bv hG U A r x := T_sub_Bv c.xr

/-- A free child of `x` is not live; in side form. -/
lemma child_not_live (c : Ctx hG U A r x) {y : V} (hyU : y ∈ U) (hyA : y ∉ A)
    (hxy : G.Adj x y) (hyp : y ≠ par hG r x) :
    ¬ MB (res (P4 G) (U ∩ side G x y)) (insert y (A ∩ side G x y))
      (univ \ (U ∩ side G x y)) := by
  intro h
  have hTy : T hG r y = side G x y := by
    rw [T_eq hG (child_ne_root hG hxy (.inr hyp)).symm, par_child hG hxy (.inr hyp)]
  have hB := Bv_child (U := U) (A := A) hxy (.inr hyp) c.xA
  have hlt : (Bv hG U A r y).card < (Bv hG U A r x).card := by
    refine card_lt_card ?_
    rw [hB, Finset.ssubset_iff_of_subset]
    · exact ⟨x, mem_Bv c.xU c.xr, fun h => not_mem_side hG.isAcyclic hxy (mem_inter.1 h).2⟩
    · intro w hw
      refine c.Bx_sub (mem_inter.2 ⟨(mem_inter.1 hw).1, T_child_sub hG hxy (.inr hyp) ?_⟩)
      rw [hTy]; exact (mem_inter.1 hw).2
  refine not_live c.hxmin hlt ⟨hyU, hyA, child_ne_root hG hxy (.inr hyp), ?_⟩
  rw [hB, ← inter_assoc, inter_eq_left.2 c.hAU]; exact h

end Ctx

/-- **Case 1**: the parent of `x` is marked. -/
theorem case1 {hG : G.IsTree} {U A : Finset V} {r x : V} (c : Ctx hG U A r x)
    (ha : par hG r x ∈ A) : SW (res (P4 G) U) A (univ \ U) := by
  classical
  set a := par hG r x with ha_def
  have hxr := c.xr
  have hxa : G.Adj x a := c.par_adj hxr
  have haU : a ∈ U := c.par_mem c.xU hxr
  have har : r ≠ a := fun e => c.hrA (e ▸ ha)
  set v := par hG r a with hv_def
  have hav : G.Adj a v := c.par_adj har
  have hvU : v ∈ U := c.par_mem haU har
  have hvA : v ∉ A := fun h => c.hind a ha v h hav
  set Ta := U ∩ T hG r a with hTa_def
  have hTa : T hG r a = side G v a := T_eq hG har
  have hBx : Bv hG U A r x = Ta := Bv_mark ha
  have hxT : x ∈ T hG r a := T_sub_par hxr (mem_T_self hG r x)
  have hvT : v ∉ T hG r a := by rw [hTa]; exact not_mem_side hG.isAcyclic hav.symm
  have haT : a ∈ Ta := mem_inter.2 ⟨haU, mem_T_self hG r a⟩
  have hxTa : x ∈ Ta := mem_inter.2 ⟨c.xU, hxT⟩
  set A' := insert x (A ∩ Ta) with hA'_def
  have hA'T : A' ⊆ Ta := insert_subset hxTa inter_subset_right
  have haA' : a ∈ A' := mem_insert_of_mem (mem_inter.2 ⟨ha, haT⟩)
  have hWa : MB (res (P4 G) Ta) A' (univ \ Ta) := by
    have := c.hx.2.2.2; rw [hBx] at this; exact this
  have hTaC : Conn G Ta := c.hU.inter (T_conn hG r a)
  -- downward bonuses in `T(a)` fail
  have hbon : ∀ f g, G.Adj f g → f ∈ Ta → g ∈ Ta → f ∉ A' → g ∉ A' → a ∉ side G f g →
      ¬ MB (res (P4 G) (Ta ∩ side G f g)) (insert g (A' ∩ side G f g))
        (univ \ (Ta ∩ side G f g)) := by
    intro f g hfg hfT hgT hfA hgA has h
    have hfx : f ≠ x := fun e => hfA (e ▸ mem_insert_self _ _)
    have hfa : f ≠ a := fun e => hfA (e ▸ haA')
    have hxs := side_not_of_nbr hxa hfx hfa has
    refine down_fail c.hAU c.hxmin haU har (by rw [hBx]) hfg (mem_inter.1 hgT).1
      (fun h => hfA (mem_insert_of_mem (mem_inter.2 ⟨h, hfT⟩)))
      (fun h => hgA (mem_insert_of_mem (mem_inter.2 ⟨h, hgT⟩))) (mem_inter.1 hgT).2 has ?_
    refine h.enlarge ?_ (inter_subset_inter_right inter_subset_left) ?_ ?_
    · exact insert_subset (mem_inter.2 ⟨hgT, self_mem_side f g⟩)
        (inter_subset_inter_right hA'T)
    · intro w hw
      simp only [A', mem_insert, mem_inter] at hw ⊢
      rcases hw with rfl | ⟨rfl | ⟨h1, _⟩, h3⟩
      · exact .inl rfl
      · exact absurd h3 hxs
      · exact .inr ⟨h1, h3⟩
    · exact insert_subset (mem_inter.2 ⟨(mem_inter.1 hgT).1, self_mem_side f g⟩)
        (fun w hw => mem_inter.2 ⟨c.hAU (mem_inter.1 hw).1, (mem_inter.1 hw).2⟩)
  -- (1a) `T(a)` with `x` is quick
  have hQ : Quick (res (P4 G) Ta) A' (univ \ Ta) :=
    adjacent_rooted hG hTaC hA'T hWa haA' (mem_insert_self _ _) hxa.symm hbon
  -- (1b) `x` has a child
  have hchild : HasChild hG U r x := by
    by_contra hnc
    have hleaf : ∀ ℓ ∈ A', G.Adj a ℓ → ∀ w ∈ Ta, G.Adj ℓ w → w = a := by
      intro ℓ hℓ haℓ w hw hℓw
      rcases mem_insert.1 hℓ with rfl | hℓ
      · by_contra hwa; exact hnc ⟨w, (mem_inter.1 hw).1, hℓw, hwa⟩
      · exact absurd haℓ (c.hind a ha ℓ (mem_inter.1 hℓ).1)
    obtain ⟨w, hwT, hwA', haw, hu⟩ := useful_child hG hTaC hA'T hWa haA' hleaf
      (fun f g haf hfg hfT hgT hfA hgA hga => hbon f g hfg hfT hgT hfA hgA
        (nbr_not_side hG haf hfg hga))
    have hwU := (mem_inter.1 hwT).1
    have hwA : w ∉ A := fun h => hwA' (mem_insert_of_mem (mem_inter.2 ⟨h, hwT⟩))
    have hxw : x ≠ w := fun e => hwA' (e ▸ mem_insert_self _ _)
    have hwv : w ≠ v := fun e => hvT (e ▸ (mem_inter.1 hwT).2)
    have hpw : par hG r w = a := par_child hG haw (.inr hwv)
    have hwr : r ≠ w := Ne.symm (child_ne_root hG haw (.inr hwv))
    have hBw : Bv hG U A r w = Ta := by rw [Bv_mark (by rw [hpw]; exact ha), hpw]
    -- a marked further neighbour of `w` completes with `x`
    have hfree : ∀ g ∈ Ta, G.Adj w g → g ≠ a → g ≠ x := fun g _ hwg _ e =>
      no_triangle hG haw hwg (e ▸ hxa)
    have hwin : ∀ g ∈ Ta, G.Adj w g → g ≠ a → g ∈ A →
        MB (res (P4 G) Ta) (insert w (A ∩ Ta)) (univ \ Ta) := by
      intro g hgT hwg hga hgA
      refine .win1 x (by simp [hxw, c.xA]) (by simpa using hxTa) (complete_of
        (P4_mem hG hxa haw hwg hxw (Ne.symm hga)) (quad_sub hxTa haT hwT hgT) ?_)
      exact quad_sub (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_of_mem (mem_inter.2 ⟨ha, haT⟩)))
        (mem_insert_of_mem (mem_insert_self _ _))
        (mem_insert_of_mem (mem_insert_of_mem (mem_inter.2 ⟨hgA, hgT⟩)))
    have hlive : Live hG U A r w := by
      refine ⟨hwU, hwA, Ne.symm hwr, ?_⟩
      rw [hBw]
      rcases hu with ⟨g, hgT, hwg, hga, hgA'⟩ | ⟨g1, h1T, g2, h2T, hw1, hw2, h1a, h2a, h12⟩
      · rcases mem_insert.1 hgA' with e | hgA
        · exact absurd e (hfree g hgT hwg hga)
        · exact hwin g hgT hwg hga (mem_inter.1 hgA).1
      · by_cases hg1 : g1 ∈ A
        · exact hwin g1 h1T hw1 h1a hg1
        by_cases hg2 : g2 ∈ A
        · exact hwin g2 h2T hw2 h2a hg2
        have hgx : ∀ g ∈ Ta, G.Adj w g → g ≠ a → g ∉ A → g ∉ insert x (insert w (A ∩ Ta)) ∧
            g ∉ univ \ Ta := fun g hgT hwg hga hgA => by
          refine ⟨?_, by simpa using hgT⟩
          simp only [mem_insert, mem_inter, not_or]
          exact ⟨hfree g hgT hwg hga, hwg.ne.symm, fun h => hgA h.1⟩
        have t1 := P4_mem hG hxa haw hw1 hxw (Ne.symm h1a)
        have t2 := P4_mem hG hxa haw hw2 hxw (Ne.symm h2a)
        have sub : ∀ g, g ∈ Ta → ({x, a, w, g} : Finset V) ⊆
            insert g (insert x (insert w (A ∩ Ta))) := fun g _ =>
          quad_sub (mem_insert_of_mem (mem_insert_self _ _))
            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
              (mem_inter.2 ⟨ha, haT⟩))))
            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (mem_insert_self _ _)
        exact MB.fork' x g1 g2 (by simp [hxw, c.xA]) (by simpa using hxTa)
          (hgx g1 h1T hw1 h1a hg1).1 (hgx g1 h1T hw1 h1a hg1).2
          (hgx g2 h2T hw2 h2a hg2).1 (hgx g2 h2T hw2 h2a hg2).2 h12
          (complete_of t1 (quad_sub hxTa haT hwT h1T) (sub g1 h1T))
          (complete_of t2 (quad_sub hxTa haT hwT h2T) (sub g2 h2T))
    have hwc : HasChild hG U r w := by
      rw [HasChild, hpw]
      rcases hu with ⟨g, hgT, hwg, hga, -⟩ | ⟨g1, h1T, -, -, hw1, -, h1a, -, -⟩
      · exact ⟨g, (mem_inter.1 hgT).1, hwg, hga⟩
      · exact ⟨g1, (mem_inter.1 h1T).1, hw1, h1a⟩
    have h1 := c.hxmin w hlive
    rw [mu_child hwc, mu_leaf hnc, hBw, hBx] at h1
    omega
  obtain ⟨cx, hcU, hxc, hca⟩ := hchild
  -- the other neighbour `u` of `v`
  obtain ⟨u, huU, hvu, hua⟩ : ∃ u ∈ U, G.Adj v u ∧ u ≠ a := by
    by_cases hvr : r = v
    · obtain ⟨u, huU, hru, hua⟩ := c.hr2 a
      exact ⟨u, huU, hvr ▸ hru, hua⟩
    · refine ⟨par hG r v, c.par_mem hvU hvr, c.par_adj hvr, fun e => ?_⟩
      have := (par_spec hG hvr).2
      rw [e, ← hTa] at this
      exact root_not_mem_T hG har this
  have huT : u ∉ T hG r a := by rw [hTa]; exact nbr_not_far hG hvu.symm hav.symm hua
  have hcT : cx ∈ T hG r a := T_sub_par hxr (T_child_sub hG hxc (.inr hca) (mem_T_self hG r cx))
  have hvx : v ≠ x := fun e => hvT (e ▸ hxT)
  have hvxA : v ∉ insert x A := by simp [hvx, hvA]
  refine .move x c.xA (by simpa using c.xU) ⟨v, hvxA, by simpa using hvU⟩
    (fun y _ _ => c.bob0 y) (fun y hy1 hy2 => ?_)
  have hyU : y ∈ U := by simpa using hy2
  have hyx : y ≠ x := fun e => hy1 (e ▸ mem_insert_self _ _)
  have hyA : y ∉ A := fun h => hy1 (mem_insert_of_mem h)
  by_cases hyT : y ∈ T hG r a
  · by_cases hyc : G.Adj x y ∧ y ≠ a
    · exact child_reply hG c.hU c.IH c.hAU c.hW c.xU hyU c.xA hyA hyc.1
        (c.child_not_live hyU hyA hyc.1 hyc.2)
    -- Alice takes `v`: paths `u-v-a-x` and `v-a-x-cx`
    have hcy : cx ≠ y := fun e => hyc ⟨e ▸ hxc, e ▸ hca⟩
    have hvy : v ≠ y := fun e => hvT (e ▸ hyT)
    have huy : u ≠ y := fun e => huT (e ▸ hyT)
    have hux : u ≠ x := fun e => huT (e ▸ hxT)
    have huc : u ≠ cx := fun e => huT (e ▸ hcT)
    have hcv : cx ≠ v := fun e => hvT (e ▸ hcT)
    have t1 := P4_mem hG hvu.symm hav.symm hxa.symm hua hvx
    have t2 := P4_mem hG hav.symm hxa.symm hxc hvx (Ne.symm hca)
    have s1 : ({u, v, a, x} : Finset V) ⊆ U := quad_sub huU hvU haU c.xU
    have s2 : ({v, a, x, cx} : Finset V) ⊆ U := quad_sub hvU haU c.xU hcU
    have hvB : v ∉ insert y (univ \ U) := by simp [hvy, hvU]
    by_cases huA : u ∈ A
    · refine .win1 v hvxA hvB (complete_of t1 s1 (quad_sub ?_ ?_ ?_ ?_))
      · exact mem_insert_of_mem (mem_insert_of_mem huA)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem ha)
      · exact mem_insert_of_mem (mem_insert_self _ _)
    by_cases hcA : cx ∈ A
    · refine .win1 v hvxA hvB (complete_of t2 s2 (quad_sub ?_ ?_ ?_ ?_))
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem ha)
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem hcA)
    refine SW.fork v u cx hvxA hvB (by simp [hvu.ne.symm, hux, huA]) (by simp [huy, huU])
      (by simp [hcv, hxc.ne.symm, hcA]) (by simp [hcy, hcU]) huc ?_ ?_ (fun z _ _ => bob1 z)
    · exact complete_of t1 s1 (quad_sub (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_self _ _))
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ha)))
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
    · exact complete_of t2 s2 (quad_sub (mem_insert_of_mem (mem_insert_self _ _))
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ha)))
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (mem_insert_self _ _))
  · -- a reply outside `T(a)` leaves the quick win
    refine quick_sw (hQ.lift inter_subset_left ?_ ?_ subset_rfl ?_) ?_
    · exact insert_subset_insert _ inter_subset_left
    · intro w hw hwA
      rcases mem_insert.1 hwA with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.2 ⟨h, hw⟩)
    · intro w hw hwB
      simp only [mem_insert, mem_sdiff, mem_univ, true_and] at hwB ⊢
      rcases hwB with rfl | h
      · exact fun h' => hyT (mem_inter.1 h').2
      · exact fun h' => h (mem_inter.1 h').1
    · rw [insert_eq]; exact card_bob _ (by simp)

end ConnectFourTrees
