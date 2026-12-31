import LeanProofs.ConnectFourTrees.Strong

/-!
# Rooted bookkeeping for the main induction

Report, "The opening". The tree is rooted at a free `r`. For a free `v ≠ r`, `B(v)` is the
component of `v` after deleting its nearest free strict ancestor: `T(v)` if the parent of `v` is
free, `T(parent)` if the parent is marked (marks are independent). `v` is live if `B(v)` wins W
with `v` added.

Deviation from the report (recorded in STATUS.md): instead of "a deepest live vertex, preferring a
free parent, then a vertex with children", the proof takes a live `x` minimising
`μ(v) = 2|B(v)| + [v has no child]`. Every use of "deeper" in the report compares a vertex `w`
with `B(w) ⊊ B(x)`, so `|B(w)| < |B(x)|` and `μ(w) < μ(x)`; the tie rule "with children" is the
`+1`. The tie rule "free parent" is not needed: Case 1 uses only that the parent `v` of `a` has
a neighbour other than `a`, which holds for `v = r` by the choice of root.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

section Rooted

variable (hG : G.IsTree) (U A : Finset V) (r : V)

/-- The board `B(v)`. -/
noncomputable def Bv (v : V) : Finset V :=
  if par hG r v ∈ A then U ∩ T hG r (par hG r v) else U ∩ T hG r v

/-- `v` is live: free, not the root, and `B(v)` wins W with `v` added. -/
def Live (v : V) : Prop :=
  v ∈ U ∧ v ∉ A ∧ v ≠ r ∧
    MB (res (P4 G) (Bv hG U A r v)) (insert v (A ∩ Bv hG U A r v)) (univ \ Bv hG U A r v)

/-- `v` has a child on the board. -/
def HasChild (v : V) : Prop := ∃ w ∈ U, G.Adj v w ∧ w ≠ par hG r v

/-- The measure minimised by the chosen live vertex. -/
noncomputable def mu (v : V) : ℕ := by
  classical exact 2 * (Bv hG U A r v).card + if HasChild hG U r v then 0 else 1

variable {hG U A r}

lemma mu_le (v : V) : mu hG U A r v ≤ 2 * (Bv hG U A r v).card + 1 := by
  classical unfold mu; split <;> omega

lemma mu_ge (v : V) : 2 * (Bv hG U A r v).card ≤ mu hG U A r v := by
  classical unfold mu; split <;> omega

lemma mu_child {v : V} (h : HasChild hG U r v) : mu hG U A r v = 2 * (Bv hG U A r v).card := by
  classical unfold mu; rw [if_pos h]; rfl

lemma mu_leaf {v : V} (h : ¬ HasChild hG U r v) :
    mu hG U A r v = 2 * (Bv hG U A r v).card + 1 := by
  classical unfold mu; rw [if_neg h]

lemma Bv_free {v : V} (h : par hG r v ∉ A) : Bv hG U A r v = U ∩ T hG r v := by
  unfold Bv; rw [if_neg h]

lemma Bv_mark {v : V} (h : par hG r v ∈ A) : Bv hG U A r v = U ∩ T hG r (par hG r v) := by
  unfold Bv; rw [if_pos h]

/-- The parent of the parent is not the vertex. -/
lemma par_par_ne {v : V} (hv : r ≠ v) (hp : r ≠ par hG r v) : v ≠ par hG r (par hG r v) := by
  intro e
  have h1 := (par_spec hG hp).2
  rw [← e] at h1
  exact root_not_mem_T hG hv (by rw [T_eq hG hv]; exact h1)

lemma T_sub_par {v : V} (hv : r ≠ v) : T hG r v ⊆ T hG r (par hG r v) := by
  by_cases hp : r = par hG r v
  · exact T_child_sub hG (par_spec hG hv).1.symm (.inl hp)
  · exact T_child_sub hG (par_spec hG hv).1.symm (.inr (par_par_ne hv hp))

lemma T_sub_Bv {v : V} (hv : r ≠ v) : U ∩ T hG r v ⊆ Bv hG U A r v := by
  unfold Bv; split
  · exact inter_subset_inter_left (T_sub_par hv)
  · exact subset_rfl

lemma mem_Bv {v : V} (hvU : v ∈ U) (hv : r ≠ v) : v ∈ Bv hG U A r v :=
  T_sub_Bv hv (mem_inter.2 ⟨hvU, mem_T_self hG r v⟩)

/-- A vertex whose board is smaller than that of a minimiser is not live. -/
lemma not_live {x w : V} (hxmin : ∀ w, Live hG U A r w → mu hG U A r x ≤ mu hG U A r w)
    (hlt : (Bv hG U A r w).card < (Bv hG U A r x).card) : ¬ Live hG U A r w := fun hl => by
  have h1 := hxmin w hl
  have h2 := mu_le (hG := hG) (U := U) (A := A) (r := r) w
  have h3 := mu_ge (hG := hG) (U := U) (A := A) (r := r) x
  omega

/-- The live test of a free child `y` of a free `x`, in side form. -/
lemma Bv_child {x y : V} (hxy : G.Adj x y) (hy : r = x ∨ y ≠ par hG r x) (hxA : x ∉ A) :
    Bv hG U A r y = U ∩ side G x y := by
  have hpar := par_child hG hxy hy
  rw [Bv_free (by rw [hpar]; exact hxA), T_eq hG (child_ne_root hG hxy hy).symm, hpar]

/-- **Downward bonuses fail.** Below a vertex `z0 ≠ r` whose subtree is no larger than `B(x)`,
a free-free edge `fg` pointing away from `z0` has a losing bonus. -/
lemma down_fail (hAU : A ⊆ U) {x z0 f g : V}
    (hxmin : ∀ w, Live hG U A r w → mu hG U A r x ≤ mu hG U A r w) (hz0U : z0 ∈ U)
    (hz0 : r ≠ z0) (hcard : (U ∩ T hG r z0).card ≤ (Bv hG U A r x).card)
    (hfg : G.Adj f g) (hgU : g ∈ U) (hfA : f ∉ A) (hgA : g ∉ A)
    (hgT : g ∈ T hG r z0) (hz0s : z0 ∉ side G f g) :
    ¬ MB (res (P4 G) (U ∩ side G f g)) (insert g (A ∩ side G f g))
      (univ \ (U ∩ side G f g)) := by
  have hpz := (par_spec hG hz0).1
  have hsub : side G f g ⊆ T hG r z0 := by
    rw [T_eq hG hz0]
    intro w hw
    by_contra hw'
    have hw2 : w ∈ side G z0 (par hG r z0) := (side_iff_not hG hpz w).2 hw'
    have := conn_side hG hfg (par hG r z0) z0 hpz.symm
      ⟨g, self_mem_side f g, by rw [← T_eq hG hz0]; exact hgT⟩ ⟨w, hw, hw2⟩
    exact hz0s this.2
  have hr : r ∉ side G f g := fun h => root_not_mem_T hG hz0 (hsub h)
  have hpg : par hG r g = f := par_eq hG hfg.symm ((side_iff_not hG hfg.symm r).2 hr)
  have hgr : r ≠ g := fun e => hr (by rw [e]; exact self_mem_side f g)
  have hB : Bv hG U A r g = U ∩ side G f g := by
    rw [Bv_free (by rw [hpg]; exact hfA), T_eq hG hgr, hpg]
  have hlt : (Bv hG U A r g).card < (Bv hG U A r x).card := by
    refine lt_of_lt_of_le (card_lt_card ?_) hcard
    rw [hB, Finset.ssubset_iff_of_subset (inter_subset_inter_left hsub)]
    exact ⟨z0, mem_inter.2 ⟨hz0U, mem_T_self hG r z0⟩, fun h => hz0s (mem_inter.1 h).2⟩
  intro h
  refine not_live hxmin hlt ⟨hgU, hgA, Ne.symm hgr, ?_⟩
  rw [hB, ← inter_assoc, inter_eq_left.2 hAU]; exact h

end Rooted

/-- **Reply at a free child.** After Alice's free `x`, Bob's `y` next to it: if the `y` side
loses with `y` added, the `x` side wins with `x` added by edge pairing, hence strongly by
induction, and the `y` side is a lost Bob attack. -/
theorem child_reply (hG : G.IsTree) {U A : Finset V} (hU : Conn G U)
    (IH : ∀ S ⊆ U, S ≠ U → Conn G S → Good G S) (hAU : A ⊆ U)
    (hW : MB (res (P4 G) U) A (univ \ U)) {x y : V} (hxU : x ∈ U) (hyU : y ∈ U) (hxA : x ∉ A)
    (hyA : y ∉ A) (hxy : G.Adj x y)
    (hny : ¬ MB (res (P4 G) (U ∩ side G x y)) (insert y (A ∩ side G x y))
      (univ \ (U ∩ side G x y))) :
    SW (res (P4 G) U) (insert x A) (insert y (univ \ U)) := by
  have hP := (edge_pairing hG hAU hW hxU hyU hxA hyA hxy).resolve_right hny
  have hyx : y ∉ insert x A := by simp [hxy.ne.symm, hyA]
  refine ld_tree (P := U ∩ side G y x) (O := U ∩ side G x y) inter_subset_left inter_subset_left
    (disj_inter (side_disjoint hG.isAcyclic hxy.symm))
    (fun h => not_mem_side hG.isAcyclic hxy.symm (mem_inter.1 h).2) hyx (insert_subset hxU hAU)
    ?_ ?_ ?_ ?_
  · intro v hv _ _
    rcases side_cover hG.connected hxy.symm v with h | h
    · exact .inl (mem_inter.2 ⟨hv, h⟩)
    · exact .inr (mem_inter.2 ⟨hv, h⟩)
  · intro t ht htU hd
    by_cases h1 : t ⊆ U ∩ side G y x
    · exact .inl h1
    by_cases h2 : t ⊆ U ∩ side G x y
    · exact .inr h2
    obtain ⟨u, hu, hu'⟩ := not_subset.1 h1
    obtain ⟨v, hv, hv'⟩ := not_subset.1 h2
    have hu2 : u ∈ side G x y := (side_cover hG.connected hxy.symm u).resolve_left
      (fun h => hu' (mem_inter.2 ⟨htU hu, h⟩))
    have hv2 : v ∈ side G y x := (side_cover hG.connected hxy.symm v).resolve_right
      (fun h => hv' (mem_inter.2 ⟨htU hv, h⟩))
    exact absurd (mem_insert_self x A)
      (disjoint_left.1 hd (P4_cross hG hxy.symm ht hv hu hv2 hu2).2)
  · have hne : U ∩ side G y x ≠ U := ne_of_mem_not hyU fun h =>
      not_mem_side hG.isAcyclic hxy.symm (mem_inter.1 h).2
    refine IH _ inter_subset_left hne (hU.inter (conn_side hG hxy.symm)) _ inter_subset_right ?_
    rw [ins_inter hAU hxU (self_mem_side y x)]; exact hP
  · refine bob_lose hyx subset_rfl ?_ ?_ hny
    · intro v hv
      simp only [mem_inter, mem_singleton] at hv
      exact hv.1 ▸ mem_insert_self _ _
    · exact insert_subset (mem_inter.2 ⟨hyU, self_mem_side x y⟩)
        (fun v hv => mem_inter.2 ⟨hAU (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩)

/-- Quick positions on a sub-board lift to the board. -/
lemma Quick.lift {Z U A1 A2 B1 B2 : Finset V} (h : Quick (res (P4 G) Z) A1 B1) (hZU : Z ⊆ U)
    (hA : A1 ⊆ A2) (hA' : ∀ v ∈ Z, v ∈ A2 → v ∈ A1) (hB1 : univ \ Z ⊆ B1)
    (hB : ∀ v ∈ Z, v ∈ B2 → v ∈ B1) : Quick (res (P4 G) U) A2 B2 := by
  have hres : res (P4 G) Z ⊆ res (P4 G) U := fun t ht =>
    mem_res.2 ⟨(mem_res.1 ht).1, (mem_res.1 ht).2.trans hZU⟩
  have hZ : ∀ {v}, v ∉ B1 → v ∈ Z := fun {v} hv => by
    by_contra h; exact hv (hB1 (by simpa using h))
  have fA : ∀ {v}, v ∉ A1 → v ∉ B1 → v ∉ A2 := fun {v} h1 h2 h => h1 (hA' v (hZ h2) h)
  have fB : ∀ {v}, v ∉ B1 → v ∉ B2 := fun {v} h2 h => h2 (hB v (hZ h2) h)
  have fI : ∀ {v x}, v ∉ insert x A1 → v ∉ B1 → v ∉ insert x A2 := fun {v x} h1 h2 => by
    simp only [mem_insert, not_or] at h1 ⊢; exact ⟨h1.1, fA h1.2 h2⟩
  rcases h with hc | ⟨x, h1, h2, hc⟩ | ⟨x, p, q, h1, h2, h3, h4, h5, h6, h7, hc1, hc2⟩
  · exact .inl ((hc.mono_H hres).mono hA)
  · exact .inr (.inl ⟨x, fA h1 h2, fB h2, (hc.mono_H hres).mono (insert_subset_insert _ hA)⟩)
  · refine .inr (.inr ⟨x, p, q, fA h1 h2, fB h2, fI h3 h4, fB h4, fI h5 h6, fB h6, h7, ?_, ?_⟩)
    · exact (hc1.mono_H hres).mono (insert_subset_insert _ (insert_subset_insert _ hA))
    · exact (hc2.mono_H hres).mono (insert_subset_insert _ (insert_subset_insert _ hA))

/-- Alice plays `b`; if the position is then quick against a pass and against every reply, and
Bob cannot complete a target in two more cells, Alice wins. -/
theorem play_quick {H : Finset (Finset V)} {A B : Finset V} {b : V} (hbA : b ∉ A) (hbB : b ∉ B)
    (hpass : Quick H (insert b A) B)
    (hrep : ∀ z, z ∉ insert b A → z ∉ B → Quick H (insert b A) (insert z B))
    (hbob1 : ∀ y, ¬ Complete H (insert y B)) (hbob2 : ∀ z y, ¬ Complete H (insert y (insert z B))) :
    SW H A B := by
  by_cases hc : Complete H (insert b A)
  · exact .win1 b hbA hbB hc
  have hex : ∃ y, y ∉ insert b A ∧ y ∉ B := by
    rcases hpass with h | ⟨x, h1, h2, _⟩ | ⟨x, _, _, h1, h2, _⟩
    · exact absurd h hc
    · exact ⟨x, h1, h2⟩
    · exact ⟨x, h1, h2⟩
  exact .move b hbA hbB hex (fun y _ _ => hbob1 y) fun z hz1 hz2 =>
    (hrep z hz1 hz2).sw (fun y => hbob2 z y)

/-- Bob's cells on a board: a set of at most two cells and the outside. -/
lemma bob2 {U : Finset V} {y z : V} (w : V) :
    ¬ Complete (res (P4 G) U) (insert w (insert z (insert y (univ \ U)))) := by
  refine bob_small res_P4' ?_ w
  refine (card_le_card fun v hv => ?_).trans (card_le_two (a := z) (b := y))
  simp only [mem_inter, mem_insert, mem_sdiff, mem_univ, true_and] at hv
  rcases hv.1 with h | h | h
  · simp [h]
  · simp [h]
  · exact absurd hv.2 h

lemma bob1 {U : Finset V} {y : V} (w : V) :
    ¬ Complete (res (P4 G) U) (insert w (insert y (univ \ U))) := by
  refine bob_small res_P4' ?_ w
  refine (card_le_card (t := {y}) fun v hv => ?_).trans (by simp)
  simp only [mem_inter, mem_insert, mem_sdiff, mem_univ, true_and] at hv
  rcases hv.1 with h | h
  · simp [h]
  · exact absurd hv.2 h

end ConnectFourTrees
