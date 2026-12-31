import LeanProofs.ConnectFourTrees.Tools2

/-!
# Case 2: replies outside `T(x)` and below a marked child

Report, Case 2, paragraphs 2-3. `p` is the free parent of `x` and `q` a neighbour of `p` other
than `x` (the parent of `p`, or another neighbour of the root). A reply outside `T(x)` is met on
the lower board (`c2_out`). A reply below a marked child `a` of `x` either leaves a free child
`d` of `a`, and Alice forks at `p` through `q` and `d`, or takes the only child of `a`, and the
degree-two mark pairing at `a` with local defence settles it (`c2_mark`).
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace Ctx

variable {hG : G.IsTree} {U A : Finset V} {r x : V}

lemma T_x_eq (c : Ctx hG U A r x) : T hG r x = side G (par hG r x) x := T_eq hG c.xr

lemma par_not_T (c : Ctx hG U A r x) : par hG r x ∉ T hG r x := by
  rw [c.T_x_eq]; exact not_mem_side hG.isAcyclic (par_spec hG c.xr).1.symm

lemma child_T (c : Ctx hG U A r x) {v w : V} (hvw : G.Adj v w) (hw : r = v ∨ w ≠ par hG r v) :
    T hG r w = side G v w := by
  rw [T_eq hG (child_ne_root hG hvw hw).symm, par_child hG hvw hw]

lemma child_sub (c : Ctx hG U A r x) {w : V} (hxw : G.Adj x w) (hw : w ≠ par hG r x) :
    T hG r w ⊆ T hG r x := T_child_sub hG hxw (.inr hw)

/-- The neighbour `q` of the free parent `p`. -/
lemma exists_q (c : Ctx hG U A r x) :
    ∃ q ∈ U, G.Adj (par hG r x) q ∧ q ≠ x ∧ q ∉ T hG r x := by
  have hxp := (par_spec hG c.xr).1
  obtain ⟨q, hqU, hpq, hqx⟩ : ∃ q ∈ U, G.Adj (par hG r x) q ∧ q ≠ x := by
    by_cases hpr : r = par hG r x
    · obtain ⟨u, huU, hru, hux⟩ := c.hr2 x
      exact ⟨u, huU, hpr ▸ hru, hux⟩
    · refine ⟨par hG r (par hG r x), c.par_mem (c.par_mem c.xU c.xr) hpr,
        (par_spec hG hpr).1, fun e => ?_⟩
      exact (par_par_ne c.xr hpr) e.symm
  refine ⟨q, hqU, hpq, hqx, ?_⟩
  rw [c.T_x_eq]; exact nbr_not_far hG hpq.symm hxp.symm hqx

/-- **Fork at `p`** through `q` and a child `d` of a marked child `a` of `x`. -/
lemma quick_via_p (c : Ctx hG U A r x) (hp : par hG r x ∉ A) {q a d : V} {B2 : Finset V}
    (hqU : q ∈ U) (hpq : G.Adj (par hG r x) q) (hqx : q ≠ x) (hqT : q ∉ T hG r x)
    (haA : a ∈ A) (hxa : G.Adj x a) (hdU : d ∈ U) (had : G.Adj a d) (hdx : d ≠ x)
    (hpB : par hG r x ∉ B2) (hqB : q ∉ B2) (hdB : d ∉ B2) :
    Quick (res (P4 G) U) (insert x A) B2 := by
  set p := par hG r x
  have hxp : G.Adj x p := (par_spec hG c.xr).1
  have hpU : p ∈ U := c.par_mem c.xU c.xr
  have hap : a ≠ p := fun e => hp (e ▸ haA)
  have hTa : T hG r a ⊆ T hG r x := c.child_sub hxa hap
  have hdT : d ∈ T hG r x := hTa (T_child_sub hG had (.inr (by
    rw [par_child hG hxa (.inr hap)]; exact hdx)) (mem_T_self hG r d))
  have hpT := c.par_not_T
  have haU := c.hAU haA
  refine quick_of_two (p := p) (q := q) (d := d) (by simp [hxp.ne.symm, hp]) hpB hqB hdB
    hpq.ne.symm (fun e => by rw [e] at hdT; exact hpT hdT) (fun e => by rw [← e] at hdT; exact hqT hdT) ?_ ?_
  · refine complete_of (P4_mem hG hpq.symm hxp.symm hxa hqx (Ne.symm hap))
      (quad_sub hqU hpU c.xU haU) (quad_sub (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_self _ _))
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haA))))
  · refine complete_of (P4_mem hG hxp.symm hxa had (Ne.symm hap) (Ne.symm hdx))
      (quad_sub hpU c.xU haU hdU) (quad_sub (mem_insert_of_mem (mem_insert_self _ _))
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haA))) (mem_insert_self _ _))

/-- Lifting a lower-board quick position with Alice's extra cells `K`. -/
lemma lift_lower (c : Ctx hG U A r x) {K Bz Bu : Finset V} (hK : K ⊆ U ∩ T hG r x)
    (hQ : Quick (res (P4 G) (U ∩ T hG r x)) (K ∪ (A ∩ (U ∩ T hG r x))) Bz)
    (hBz : univ \ (U ∩ T hG r x) ⊆ Bz) (hB : ∀ v ∈ U ∩ T hG r x, v ∈ Bu → v ∈ Bz) :
    Quick (res (P4 G) U) (K ∪ A) Bu :=
  hQ.lift inter_subset_left (union_subset_union_right inter_subset_left)
    (fun v hv h => by
      rcases mem_union.1 h with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.2 ⟨h, hv⟩)) hBz hB

lemma ins_union {s : Finset V} (a : V) : insert a s = {a} ∪ s := insert_eq a s

lemma ins2_union {s : Finset V} (a b : V) : insert a (insert b s) = {a, b} ∪ s := by
  ext; simp [or_assoc]

/-- **Reply outside `T(x)`.** -/
theorem c2_out (c : Ctx hG U A r x) (hp : par hG r x ∉ A)
    (hnc : ¬ Complete (res (P4 G) (U ∩ T hG r x)) (insert x (A ∩ (U ∩ T hG r x))))
    {y : V} (hyU : y ∈ U) (hyA : y ∉ insert x A) (hyT : y ∉ T hG r x) :
    SW (res (P4 G) U) (insert x A) (insert y (univ \ U)) := by
  have hxT : x ∈ U ∩ T hG r x := mem_inter.2 ⟨c.xU, mem_T_self hG r x⟩
  have hB : ∀ z, ∀ v ∈ U ∩ T hG r x, v ∈ insert z (insert y (univ \ U)) →
      v ∈ insert z (univ \ (U ∩ T hG r x)) := by
    intro z v hv h
    simp only [mem_insert, mem_sdiff, mem_univ, true_and] at h ⊢
    rcases h with h | rfl | h
    · exact .inl h
    · exact absurd (mem_inter.1 hv).2 hyT
    · exact .inr fun h' => h (mem_inter.1 h').1
  by_cases hm : ∃ m ∈ A, G.Adj x m
  · obtain ⟨m, hmA, hxm⟩ := hm
    have hQ := c.lower_marked hp hmA hxm
    refine quick_sw (hQ.lift inter_subset_left (insert_subset_insert _ inter_subset_left)
      (fun v hv h => ?_) subset_rfl ?_) ?_
    · rcases mem_insert.1 h with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.2 ⟨h, hv⟩)
    · intro v hv h
      rcases mem_insert.1 h with rfl | h
      · exact absurd (mem_inter.1 hv).2 hyT
      · exact absurd (mem_inter.1 hv).1 (mem_sdiff.1 h).2
    · rw [insert_eq]; exact card_bob _ (by simp)
  have hnm : ∀ m ∈ A, G.Adj x m → m = par hG r x := fun m h1 h2 => absurd ⟨m, h1, h2⟩ hm
  obtain ⟨b, hbU, hxb, hbp, hbA, hQb, -⟩ := c.lower_free hp hnm hnc
  have hbT : b ∈ U ∩ T hG r x := mem_inter.2 ⟨hbU, c.child_sub hxb hbp (mem_T_self hG r b)⟩
  have hbK : ({b, x} : Finset V) ⊆ U ∩ T hG r x := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hbT
    · exact hxT
  have hlift : ∀ z, z ∉ insert b (insert x A) →
      Quick (res (P4 G) U) (insert b (insert x A)) (insert z (insert y (univ \ U))) := by
    intro z hz
    have hQ := hQb z (fun h => hz (by
      simp only [mem_insert, mem_inter] at h ⊢; tauto))
    rw [ins2_union] at hQ ⊢
    exact c.lift_lower hbK hQ (subset_insert _ _) (hB z)
  have hyb : y ∉ insert b (insert x A) := by
    simp only [mem_insert, not_or] at hyA ⊢
    exact ⟨fun e => hyT (e ▸ (mem_inter.1 hbT).2), hyA⟩
  have hpass := hlift y hyb
  rw [insert_eq_of_mem (mem_insert_self y _)] at hpass
  refine play_quick (by simp [hxb.ne.symm, hbA]) (by
    simp only [mem_insert, mem_sdiff, mem_univ, true_and, not_or, not_not]
    exact ⟨fun e => hyT (e ▸ (mem_inter.1 hbT).2), hbU⟩) hpass
    (fun z hz _ => hlift z hz) (fun w => bob1 w) (fun z w => bob2 w)

/-- **Reply below a marked child** `a` of `x`. -/
theorem c2_mark (c : Ctx hG U A r x) (hp : par hG r x ∉ A) {a y : V} (haA : a ∈ A)
    (hxa : G.Adj x a) (hyU : y ∈ U) (hyA : y ∉ insert x A) (hyT : y ∈ T hG r a) (hya : y ≠ a) :
    SW (res (P4 G) U) (insert x A) (insert y (univ \ U)) := by
  obtain ⟨q, hqU, hpq, hqx, hqT⟩ := c.exists_q
  have hap : a ≠ par hG r x := fun e => hp (e ▸ haA)
  have hTa : T hG r a = side G x a := c.child_T hxa (.inr hap)
  have hTax : T hG r a ⊆ T hG r x := c.child_sub hxa hap
  have hyx : y ≠ x := fun e => hyA (e ▸ mem_insert_self _ _)
  have hyA' : y ∉ A := fun h => hyA (mem_insert_of_mem h)
  have hpT := c.par_not_T
  by_cases hd : ∃ d ∈ U, G.Adj a d ∧ d ≠ x ∧ d ≠ y
  · obtain ⟨d, hdU, had, hdx, hdy⟩ := hd
    refine quick_sw (c.quick_via_p hp hqU hpq hqx hqT haA hxa hdU had hdx ?_ ?_ ?_) ?_
    · simp only [mem_insert, mem_sdiff, mem_univ, true_and, not_or, not_not]
      exact ⟨fun e => hpT (e ▸ hTax hyT), c.par_mem c.xU c.xr⟩
    · simp only [mem_insert, mem_sdiff, mem_univ, true_and, not_or, not_not]
      exact ⟨fun e => hqT (e ▸ hTax hyT), hqU⟩
    · simp only [mem_insert, mem_sdiff, mem_univ, true_and, not_or, not_not]
      exact ⟨hdy, hdU⟩
    · rw [ins_union]; exact card_bob _ (by simp)
  push Not at hd
  have hpa : par hG r a = x := par_child hG hxa (.inr hap)
  obtain ⟨c1, hac1, hc1, hyc1⟩ := below_child hG hyT hya
  have hc1x : c1 ≠ x := by
    rcases hc1 with h | h
    · exact absurd h (fun e => c.hrA (e ▸ haA))
    · rwa [hpa] at h
  have hTc1 : T hG r c1 = side G a c1 := c.child_T hac1 hc1
  have hc1U : c1 ∈ U := c.hU.toward_mem hG (c.hAU haA) hyU hac1 (hTc1 ▸ hyc1)
  have hay : G.Adj a y := by
    have := hd c1 hc1U hac1 hc1x
    rw [← this]; exact hac1
  have hdeg : ∀ v ∈ U, G.Adj a v → v = x ∨ v = y := by
    intro v hv hav
    by_cases hvx : v = x
    · exact .inl hvx
    · exact .inr (hd v hv hav hvx)
  have hsec : ¬ MB (res (P4 G) (U ∩ side G x a)) (insert y (A ∩ side G x a))
      (univ \ (U ∩ side G x a)) := by
    intro h
    have hpy : par hG r y = a := par_child hG hay (.inr (by rw [hpa]; exact hyx))
    have hBy : Bv hG U A r y = U ∩ side G x a := by
      rw [Bv_mark (by rw [hpy]; exact haA), hpy, hTa]
    refine not_live c.hxmin ?_ ⟨hyU, hyA', fun e => ?_, ?_⟩
    · rw [hBy]
      refine card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨x, mem_Bv c.xU c.xr, ?_⟩)
      · intro v hv
        exact c.Bx_sub (mem_inter.2 ⟨(mem_inter.1 hv).1, hTax (hTa ▸ (mem_inter.1 hv).2)⟩)
      · exact fun h => not_mem_side hG.isAcyclic hxa (mem_inter.1 h).2
    · exact root_not_mem_T hG c.xr (e ▸ hTax hyT)
    · rw [hBy, ← inter_assoc, inter_eq_left.2 c.hAU]; exact h
  have hfirst := (mark_pairing hG c.hU c.hAU c.hW haA c.xU hyU c.xA hyA' hxa.symm hay hyx.symm
    hdeg).resolve_right hsec
  have hxs : x ∈ side G y a := by
    refine (side_adj hxa ?_).2 (self_mem_side y a)
    intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hyx h1.symm
    · exact hxa.ne h1
  refine ld_tree (P := U ∩ side G y a) (O := U ∩ side G a y) inter_subset_left inter_subset_left
    (disj_inter (side_disjoint hG.isAcyclic hay.symm))
    (fun h => not_mem_side hG.isAcyclic hay.symm (mem_inter.1 h).2) hyA
    (insert_subset c.xU c.hAU) ?_ ?_ ?_ ?_
  · intro v hv _ _
    rcases side_cover hG.connected hay.symm v with h | h
    · exact .inl (mem_inter.2 ⟨hv, h⟩)
    · exact .inr (mem_inter.2 ⟨hv, h⟩)
  · intro t ht htU hd'
    by_cases h1 : t ⊆ U ∩ side G y a
    · exact .inl h1
    by_cases h2 : t ⊆ U ∩ side G a y
    · exact .inr h2
    obtain ⟨u, hu, hu'⟩ := not_subset.1 h1
    obtain ⟨v, hv, hv'⟩ := not_subset.1 h2
    have hu2 : u ∈ side G a y := (side_cover hG.connected hay.symm u).resolve_left
      (fun h => hu' (mem_inter.2 ⟨htU hu, h⟩))
    have hv2 : v ∈ side G y a := (side_cover hG.connected hay.symm v).resolve_right
      (fun h => hv' (mem_inter.2 ⟨htU hv, h⟩))
    exact absurd (mem_insert_of_mem haA)
      (disjoint_left.1 hd' (P4_cross hG hay.symm ht hv hu hv2 hu2).2)
  · have hne : U ∩ side G y a ≠ U := ne_of_mem_not hyU fun h =>
      not_mem_side hG.isAcyclic hay.symm (mem_inter.1 h).2
    refine c.IH _ inter_subset_left hne (c.hU.inter (conn_side hG hay.symm)) _
      inter_subset_right ?_
    rw [ins_inter c.hAU c.xU hxs]; exact hfirst
  · have hsub : side G a y ⊆ side G x a := side_nest hG.isAcyclic hxa hay hyx
    refine bob_lose (Z := U ∩ side G x a) hyA (inter_subset_inter_left hsub) ?_ ?_ hsec
    · intro v hv
      simp only [mem_inter, mem_singleton] at hv
      exact hv.1 ▸ mem_insert_self _ _
    · exact insert_subset (mem_inter.2 ⟨hyU, hsub (self_mem_side a y)⟩)
        (fun v hv => mem_inter.2 ⟨c.hAU (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩)

end Ctx

end ConnectFourTrees
