import LeanProofs.ConnectFourTrees.Game

/-!
# Trees: sides of an edge and the four-vertex path targets

For adjacent `a b` in a tree `G`, `side G a b` is the set of vertices on `b`'s side of the edge:
those reachable from `b` once the edge is deleted. Every edge of a tree is a bridge, so the two
sides partition the vertices; an edge other than `ab` never crosses between them; and the side
beyond a further edge `bc` lies inside `b`'s side. The targets of Connect Four are the vertex sets
of paths on four vertices; a target meeting both sides of an edge contains both of its ends.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The vertices on `b`'s side of the edge `ab`. -/
noncomputable def side (a b : V) : Finset V := by
  classical exact univ.filter fun w => (G.deleteEdges {s(a, b)}).Reachable w b

variable {G}

lemma mem_side {a b w : V} : w ∈ side G a b ↔ (G.deleteEdges {s(a, b)}).Reachable w b := by
  classical simp [side]

attribute [irreducible] side

lemma self_mem_side (a b : V) : b ∈ side G a b := mem_side.2 (Reachable.refl _)

lemma del_comm (a b : V) : G.deleteEdges {s(a, b)} = G.deleteEdges {s(b, a)} := by
  rw [Sym2.eq_swap]

lemma not_mem_side (hG : G.IsAcyclic) {a b : V} (hab : G.Adj a b) : a ∉ side G a b := by
  rw [mem_side]
  exact (isAcyclic_iff_forall_adj_isBridge.1 hG hab : G.IsBridge s(a, b))

/-- The sides of an edge are disjoint. -/
lemma side_disjoint (hG : G.IsAcyclic) {a b : V} (hab : G.Adj a b) :
    Disjoint (side G a b) (side G b a) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rw [mem_side] at h1 h2
  rw [← del_comm] at h2
  exact not_mem_side hG hab (mem_side.2 (h2.symm.trans h1))

/-- An edge other than `ab` stays on one side. -/
lemma side_adj {a b p q : V} (hpq : G.Adj p q) (hne : s(p, q) ≠ s(a, b)) :
    p ∈ side G a b ↔ q ∈ side G a b := by
  have hadj : (G.deleteEdges {s(a, b)}).Adj p q := by
    rw [deleteEdges_adj]; exact ⟨hpq, by simpa using hne⟩
  rw [mem_side, mem_side]
  exact ⟨fun h => hadj.symm.reachable.trans h, fun h => hadj.reachable.trans h⟩

/-- Every vertex of a connected graph lies on one of the two sides of an edge. -/
lemma side_cover (hc : G.Connected) {a b : V} (hab : G.Adj a b) (w : V) :
    w ∈ side G a b ∨ w ∈ side G b a := by
  have key : ∀ u v (p : G.Walk u v), v = a → u ∈ side G a b ∨ u ∈ side G b a := by
    intro u v p hv
    induction p with
    | nil => subst hv; exact .inr (self_mem_side _ _)
    | @cons u v' _ huv _ ih =>
        by_cases he : s(u, v') = s(a, b)
        · rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
          · subst h1; exact .inr (self_mem_side b _)
          · subst h1; exact .inl (self_mem_side a _)
        · have he' : s(u, v') ≠ s(b, a) := fun h => he (h.trans Sym2.eq_swap)
          rcases ih hv with h | h
          · exact .inl ((side_adj huv he).2 h)
          · exact .inr ((side_adj huv he').2 h)
  obtain ⟨p⟩ := hc.preconnected w a
  exact key w a p rfl

lemma side_iff_not (hG : G.IsTree) {a b : V} (hab : G.Adj a b) (w : V) :
    w ∈ side G a b ↔ w ∉ side G b a :=
  ⟨fun h h' => disjoint_left.1 (side_disjoint hG.isAcyclic hab) h h',
    fun h => (side_cover hG.connected hab w).resolve_right h⟩

/-- Nesting: the side beyond `bc` lies inside `b`'s side of `ab`, for `c ≠ a`. -/
lemma side_nest (hG : G.IsAcyclic) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : c ≠ a) : side G b c ⊆ side G a b := by
  intro w hw
  rw [mem_side] at hw
  obtain ⟨p⟩ := hw
  -- every vertex of a walk to `c` avoiding `bc` lies on `b`'s side of `ab`
  have key : ∀ x y (p : (G.deleteEdges {s(b, c)}).Walk x y), y = c → x ∈ side G a b := by
    intro x y p hy
    induction p with
    | nil =>
        have hne : s(c, b) ≠ s(a, b) := by
          intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hca h1
          · exact hbc.ne h1.symm
        subst hy
        exact (side_adj hbc.symm hne).2 (self_mem_side a b)
    | @cons u v y' huv q ih =>
        rw [deleteEdges_adj] at huv
        by_cases he : s(u, v) = s(a, b)
        · rcases Sym2.eq_iff.1 he with ⟨_, h2⟩ | ⟨_, h2⟩
          · have hr : (G.deleteEdges {s(b, c)}).Reachable v y' := ⟨q⟩
            rw [h2, hy] at hr
            exact absurd hr (isAcyclic_iff_forall_adj_isBridge.1 hG hbc : G.IsBridge s(b, c))
          · have hv := ih hy
            rw [h2] at hv
            exact absurd hv (not_mem_side hG hab)
        · exact (side_adj huv.1 he).2 (ih hy)
  exact key w c p rfl

/-! ## Targets -/

/-- Vertex sets of paths on four vertices. -/
def IsP4 (G : SimpleGraph V) (t : Finset V) : Prop :=
  ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ a ≠ c ∧ b ≠ d ∧ a ≠ d ∧ t = {a, b, c, d}

/-- The Connect Four targets of `G`. -/
noncomputable def P4 (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact univ.filter fun t => IsP4 G t

lemma mem_P4 {t : Finset V} : t ∈ P4 G ↔ IsP4 G t := by
  classical simp [P4]

/-- A target meeting both sides of an edge contains both of its ends. -/
lemma P4_cross (hG : G.IsTree) {a b : V} (hab : G.Adj a b) {t : Finset V} (ht : t ∈ P4 G)
    {x y : V} (hx : x ∈ t) (hy : y ∈ t) (hxs : x ∈ side G a b) (hys : y ∈ side G b a) :
    a ∈ t ∧ b ∈ t := by
  by_contra hn
  obtain ⟨p, q, r, s, h1, h2, h3, -, -, -, rfl⟩ := mem_P4.1 ht
  have ne : ∀ u v, u ∈ ({p, q, r, s} : Finset V) → v ∈ ({p, q, r, s} : Finset V) →
      s(u, v) ≠ s(a, b) := by
    intro u v hu hv he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn ⟨hu, hv⟩
    · exact hn ⟨hv, hu⟩
  have e1 := side_adj h1 (ne p q (by simp) (by simp))
  have e2 := side_adj h2 (ne q r (by simp) (by simp))
  have e3 := side_adj h3 (ne r s (by simp) (by simp))
  have hy' : y ∉ side G a b := fun h => disjoint_left.1 (side_disjoint hG.isAcyclic hab) h hys
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> tauto

/-! ## Walks crossing an edge -/

/-- A walk in a subgraph of `G` that starts on `d`'s side of `cd` and ends off it passes through
`c` and `d`: both are reachable from its start in that subgraph. -/
lemma walk_cross {G' : SimpleGraph V} (hle : G' ≤ G) {c d : V} :
    ∀ x y (p : G'.Walk x y), x ∈ side G c d → y ∉ side G c d →
      G'.Reachable x c ∧ G'.Reachable x d := by
  intro x y p
  induction p with
  | nil => intro h1 h2; exact absurd h1 h2
  | @cons u v w huv q ih =>
      intro h1 h2
      by_cases hv : v ∈ side G c d
      · obtain ⟨r1, r2⟩ := ih hv h2
        exact ⟨huv.reachable.trans r1, huv.reachable.trans r2⟩
      · have he : s(u, v) = s(c, d) := by
          by_contra he; exact hv ((side_adj (hle huv) he).1 h1)
        rcases Sym2.eq_iff.1 he with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [← h3, ← h4]; exact ⟨Reachable.refl _, huv.reachable⟩
        · rw [← h3, ← h4]; exact ⟨huv.reachable, Reachable.refl _⟩

/-! ## Connected boards -/

/-- A set of vertices of a tree is connected if, whenever it meets both sides of an edge, it
contains both ends of the edge. -/
def Conn (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a b, G.Adj a b → (∃ x ∈ U, x ∈ side G a b) → (∃ y ∈ U, y ∈ side G b a) → a ∈ U ∧ b ∈ U

lemma conn_univ : Conn G univ := fun a b _ _ _ => ⟨mem_univ a, mem_univ b⟩

/-- A side of an edge is connected. -/
lemma conn_side (hG : G.IsTree) {a b : V} (hab : G.Adj a b) : Conn G (side G a b) := by
  intro c d hcd ⟨x, hx, hxs⟩ ⟨y, hy, hys⟩
  have hx' := mem_side.1 hx
  have hy' := mem_side.1 hy
  obtain ⟨p⟩ := hx'.trans hy'.symm
  have hyn : y ∉ side G c d := fun h => disjoint_left.1 (side_disjoint hG.isAcyclic hcd) h hys
  obtain ⟨rc, rd⟩ := walk_cross (G := G) (deleteEdges_le _) x y p hxs hyn
  exact ⟨mem_side.2 (rc.symm.trans hx'), mem_side.2 (rd.symm.trans hx')⟩

lemma Conn.inter {U W : Finset V} (hU : Conn G U) (hW : Conn G W) : Conn G (U ∩ W) := by
  intro a b hab ⟨x, hx, hxs⟩ ⟨y, hy, hys⟩
  obtain ⟨h1, h2⟩ := hU a b hab ⟨x, (mem_inter.1 hx).1, hxs⟩ ⟨y, (mem_inter.1 hy).1, hys⟩
  obtain ⟨h3, h4⟩ := hW a b hab ⟨x, (mem_inter.1 hx).2, hxs⟩ ⟨y, (mem_inter.1 hy).2, hys⟩
  exact ⟨mem_inter.2 ⟨h1, h3⟩, mem_inter.2 ⟨h2, h4⟩⟩

/-! ## Rooting -/

/-- For `w ≠ v` there is a neighbour `p` of `v` with `w` on `p`'s side of `vp`. -/
lemma exists_toward (hG : G.IsTree) {v w : V} (hne : w ≠ v) : ∃ p, G.Adj v p ∧ w ∈ side G v p := by
  have key : ∀ x y (q : G.Walk x y), y = v → x ≠ v → ∃ p, G.Adj v p ∧ x ∈ side G v p := by
    intro x y q
    induction q with
    | nil => intro h1 h2; exact absurd h1 h2
    | @cons u u1 y' hu q ih =>
        intro hy hu'
        by_cases h1 : u1 = v
        · subst h1; exact ⟨u, hu.symm, self_mem_side _ _⟩
        · obtain ⟨p, hp, hps⟩ := ih hy h1
          refine ⟨p, hp, (side_adj hu ?_).2 hps⟩
          intro he
          rcases Sym2.eq_iff.1 he with ⟨h3, _⟩ | ⟨_, h4⟩
          · exact hu' h3
          · exact h1 h4
  obtain ⟨q⟩ := hG.connected.preconnected w v
  exact key w v q rfl hne

/-- That neighbour is unique. -/
lemma toward_unique (hG : G.IsTree) {v w p q : V} (hp : G.Adj v p) (hq : G.Adj v q)
    (hwp : w ∈ side G v p) (hwq : w ∈ side G v q) : p = q := by
  by_contra hpq
  have := side_nest hG.isAcyclic hp.symm hq (Ne.symm hpq) hwq
  exact disjoint_left.1 (side_disjoint hG.isAcyclic hp) hwp this

/-- The parent of `v` when the tree is rooted at `r` (for `v ≠ r`; `r` itself otherwise). -/
noncomputable def par (hG : G.IsTree) (r v : V) : V := by
  classical
  exact if h : r = v then v else Classical.choose (exists_toward hG h)

variable (hG : G.IsTree)

lemma par_spec {r v : V} (h : r ≠ v) : G.Adj v (par hG r v) ∧ r ∈ side G v (par hG r v) := by
  classical
  unfold par
  rw [dif_neg h]
  exact Classical.choose_spec (exists_toward hG h)

lemma par_eq {r v p : V} (hp : G.Adj v p) (hr : r ∈ side G v p) : par hG r v = p := by
  have h : r ≠ v := by rintro rfl; exact not_mem_side hG.isAcyclic hp hr
  obtain ⟨h1, h2⟩ := par_spec hG h
  exact toward_unique hG h1 hp h2 hr

/-- The subtree below `v` when rooted at `r`. -/
noncomputable def T (r v : V) : Finset V := by
  classical exact if r = v then univ else side G (par hG r v) v

lemma T_eq {r v : V} (h : r ≠ v) : T hG r v = side G (par hG r v) v := by
  classical unfold T; rw [if_neg h]

lemma mem_T_self (r v : V) : v ∈ T hG r v := by
  classical
  by_cases h : r = v
  · unfold T; rw [if_pos h]; exact mem_univ v
  · rw [T_eq hG h]; exact self_mem_side _ _

lemma root_not_mem_T {r v : V} (h : r ≠ v) : r ∉ T hG r v := by
  rw [T_eq hG h]
  intro h'
  exact disjoint_left.1 (side_disjoint hG.isAcyclic (par_spec hG h).1.symm) h' (par_spec hG h).2

lemma T_conn (r v : V) : Conn G (T hG r v) := by
  classical
  by_cases h : r = v
  · unfold T; rw [if_pos h]; exact conn_univ
  · rw [T_eq hG h]; exact conn_side hG (par_spec hG h).1.symm

/-- A neighbour of `v` other than its parent has parent `v`. -/
lemma par_child {r v c : V} (hvc : G.Adj v c) (hc : r = v ∨ c ≠ par hG r v) :
    par hG r c = v := by
  apply par_eq hG hvc.symm
  by_cases h : r = v
  · subst h; exact self_mem_side _ _
  · have hc' := hc.resolve_left h
    rw [side_iff_not hG hvc.symm]
    intro hr
    have := side_nest hG.isAcyclic (par_spec hG h).1.symm hvc hc' hr
    exact root_not_mem_T hG h (by rw [T_eq hG h]; exact this)

lemma child_ne_root {r v c : V} (hvc : G.Adj v c) (hc : r = v ∨ c ≠ par hG r v) : c ≠ r := by
  rintro rfl
  rcases hc with h | h
  · exact hvc.ne h.symm
  · have hp := par_eq hG hvc (self_mem_side v c)
    exact h hp.symm

/-- The subtree of a child lies in the subtree of its parent. -/
lemma T_child_sub {r v c : V} (hvc : G.Adj v c) (hc : r = v ∨ c ≠ par hG r v) :
    T hG r c ⊆ T hG r v := by
  classical
  rw [T_eq hG (child_ne_root hG hvc hc).symm, par_child hG hvc hc]
  by_cases h : r = v
  · unfold T; rw [if_pos h]; exact subset_univ _
  · rw [T_eq hG h]; exact side_nest hG.isAcyclic (par_spec hG h).1.symm hvc (hc.resolve_left h)

lemma T_child_ne {r v c : V} (hvc : G.Adj v c) (hc : r = v ∨ c ≠ par hG r v) :
    v ∉ T hG r c := by
  rw [T_eq hG (child_ne_root hG hvc hc).symm, par_child hG hvc hc]
  exact not_mem_side hG.isAcyclic hvc

/-- A vertex strictly below `v` lies below a child of `v`. -/
lemma below_child {r v w : V} (hw : w ∈ T hG r v) (hne : w ≠ v) :
    ∃ c, G.Adj v c ∧ (r = v ∨ c ≠ par hG r v) ∧ w ∈ T hG r c := by
  obtain ⟨c, hvc, hwc⟩ := exists_toward hG hne
  have hc : r = v ∨ c ≠ par hG r v := by
    by_cases h : r = v
    · exact .inl h
    · refine .inr fun e => ?_
      rw [T_eq hG h] at hw
      rw [e] at hwc
      exact disjoint_left.1 (side_disjoint hG.isAcyclic (par_spec hG h).1.symm) hw hwc
  refine ⟨c, hvc, hc, ?_⟩
  rw [T_eq hG (child_ne_root hG hvc hc).symm, par_child hG hvc hc]
  exact hwc

/-- A vertex outside the subtree of `v ≠ r` lies on the parent's side. -/
lemma not_T {r v w : V} (h : r ≠ v) (hw : w ∉ T hG r v) : w ∈ side G v (par hG r v) := by
  rw [T_eq hG h] at hw
  rw [side_iff_not hG (par_spec hG h).1]
  exact hw

/-- A target meeting the subtree of `v ≠ r` and its outside contains `v` and its parent. -/
lemma P4_cross_T {r v : V} (h : r ≠ v) {t : Finset V} (ht : t ∈ P4 G) {x y : V} (hx : x ∈ t)
    (hy : y ∈ t) (hxT : x ∈ T hG r v) (hyT : y ∉ T hG r v) : v ∈ t ∧ par hG r v ∈ t := by
  rw [T_eq hG h] at hxT
  have := P4_cross hG (par_spec hG h).1.symm ht hx hy hxT (not_T hG h hyT)
  exact ⟨this.2, this.1⟩

end ConnectFourTrees
