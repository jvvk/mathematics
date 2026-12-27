import LeanProofs.CubeTiling.Forest
import LeanProofs.CubeTiling.Position

/-!
# Rooted trees given by parent maps, and the axes of their edges (Section 10.1)

An edge is named by its lower end. `R.st v` is the step into `v`. A vertex `v` is a *copy* if its
opposite is an ancestor; then its step equals the step into an earlier vertex. The other vertices are
*seeds*, and two seeds with the same axis are equal or opposite.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `u` is an ancestor of `v`, or equal to it. -/
def Le (p : V → Option V) (u v : V) : Prop := Relation.ReflTransGen (fun a b => p b = some a) u v

/-- `p` is a tree with root `o`. -/
structure RT (p : V → Option V) (o : V) : Prop where
  acyc : Acyc p
  root : p o = none
  uniq : ∀ v, p v = none → v = o

variable {p : V → Option V} {o : V}

theorem Le.refl (v : V) : Le p v v := Relation.ReflTransGen.refl
theorem Le.trans {a b c : V} (h : Le p a b) (h' : Le p b c) : Le p a c :=
  Relation.ReflTransGen.trans h h'
theorem Le.parent {v u : V} (h : p v = some u) : Le p u v := Relation.ReflTransGen.single h

theorem le_iff {v u z : V} (h : p v = some u) : Le p z v ↔ z = v ∨ Le p z u := by
  constructor
  · intro h'
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨w, h1, h2⟩
    · exact Or.inl e.symm
    · rw [h] at h2; cases h2; exact Or.inr h1
  · rintro (rfl | h')
    · exact Le.refl _
    · exact h'.trans (Le.parent h)

theorem le_of_none {v z : V} (h : p v = none) (h' : Le p z v) : z = v := by
  rcases Relation.ReflTransGen.cases_tail h' with e | ⟨w, -, h2⟩
  · exact e.symm
  · rw [h] at h2; cases h2

theorem Le.child {u v : V} (h : Le p u v) (hne : u ≠ v) : ∃ z, p z = some u ∧ Le p z v := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨z, h1, h2⟩
  · exact absurd e hne
  · exact ⟨z, h1, h2⟩

theorem Le.total {a b v : V} (ha : Le p a v) (hb : Le p b v) : Le p a b ∨ Le p b a := by
  induction ha with
  | refl => exact Or.inr hb
  | @tail u w h1 h2 ih =>
    rcases (le_iff h2).1 hb with rfl | h
    · exact Or.inl (h1.trans (Le.parent h2))
    · exact ih h

namespace RT
variable (H : RT p o)
include H

theorem antisymm {u v : V} (h : Le p u v) (h' : Le p v u) : u = v := by
  by_contra hne
  have h1 : Relation.TransGen (fun a b => p b = some a) u v :=
    (Relation.reflTransGen_iff_eq_or_transGen.1 h).resolve_left fun e => hne e.symm
  exact (WellFounded.transGen H.acyc).asymmetric _ _ (h1.trans_left h') (h1.trans_left h')

theorem not_le_parent {u v : V} (h : p v = some u) : ¬ Le p v u := fun h' => by
  have := H.antisymm (Le.parent h) h'
  subst this
  exact H.acyc.asymmetric _ _ h h

theorem ne_parent {u v : V} (h : p v = some u) : u ≠ v := fun e =>
  H.not_le_parent h (e ▸ Le.refl _)

theorem induct {P : V → Prop} (h0 : P o) (h1 : ∀ v u, p v = some u → P u → P v) (v : V) : P v := by
  induction v using H.acyc.induction with
  | _ v ih =>
    rcases e : p v with _ | u
    · rw [H.uniq v e]; exact h0
    · exact h1 v u e (ih u e)

theorem root_le (v : V) : Le p o v :=
  H.induct (P := fun v => Le p o v) (Le.refl _) (fun _ _ h h' => h'.trans (Le.parent h)) v

theorem exists_parent {v : V} (h : v ≠ o) : ∃ u, p v = some u := by
  rcases e : p v with _ | u
  · exact absurd (H.uniq v e) h
  · exact ⟨u, rfl⟩

end RT

/-- The graph of a parent map. -/
def gr (p : V → Option V) : SimpleGraph V := SimpleGraph.fromRel fun u v => p u = some v

theorem RT.adj (H : RT p o) {u v : V} : (gr p).Adj u v ↔ p u = some v ∨ p v = some u := by
  simp only [gr, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · rintro (h | h)
    · exact ⟨(H.ne_parent h).symm, Or.inl h⟩
    · exact ⟨H.ne_parent h, Or.inr h⟩

theorem RT.connected (H : RT p o) : (gr p).Connected := by
  have h : ∀ v, (gr p).Reachable o v := H.induct (P := fun v => (gr p).Reachable o v)
    (Reachable.refl _) fun v u h h' => h'.trans (H.adj.2 (Or.inr h)).reachable
  haveI : Nonempty V := ⟨o⟩
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

theorem RT.isTree (H : RT p o) : (gr p).IsTree := by
  classical
  haveI : Nonempty V := ⟨o⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨H.connected, ?_⟩
  have hsub : (gr p).edgeFinset ⊆ (univ.erase o).image fun v => s(v, (p v).getD v) := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, H.adj] at he
      have hno : ∀ {x y : V}, p x = some y → x ∈ univ.erase o := fun {x y} h =>
        Finset.mem_erase.2 ⟨fun e => (by rw [e, H.root] at h; cases h), mem_univ _⟩
      rcases he with h | h
      · exact mem_image.2 ⟨u, hno h, by simp [h]⟩
      · exact mem_image.2 ⟨v, hno h, by simp [h, Sym2.eq_swap]⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (mem_univ o), Finset.card_univ] at h1
  have h2 := H.connected.card_vert_le_card_edgeSet_add_one
  have h3 : Nat.card (gr p).edgeSet = #(gr p).edgeFinset := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  rw [h3, Nat.card_eq_fintype_card] at h2 ⊢
  have : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- A walk that enters the set of descendants of `z` uses the edge above `z`. -/
theorem RT.enter (H : RT p o) {z y : V} (hz : p z = some y) {u v : V} (w : (gr p).Walk u v)
    (hu : ¬ Le p z u) (hv : Le p z v) : ∃ d ∈ w.darts, d.fst = y ∧ d.snd = z := by
  induction w with
  | nil => exact absurd hv hu
  | @cons a b c h w ih =>
    by_cases hb : Le p z b
    · rcases H.adj.1 h with h' | h'
      · exact absurd (hb.trans (Le.parent h')) hu
      · rcases (le_iff h').1 hb with rfl | h2
        · rw [hz] at h'; cases h'
          exact ⟨⟨(y, z), h⟩, by simp, rfl, rfl⟩
        · exact absurd h2 hu
    · obtain ⟨d, hd, h1⟩ := ih hb hv
      exact ⟨d, by simp [hd], h1⟩

variable {ι : Type*} [DecidableEq ι] {opp : V → V}

namespace Rolling
variable (R : Rolling opp (gr p) ι)

/-- The step into `v`. -/
def st (v : V) : ι → ℤ := match p v with
  | some u => R.face u v
  | none => 0

theorem st_eq {v u : V} (h : p v = some u) : R.st v = R.face u v := by simp [st, h]

/-- `i` is the axis of the edge into `v`. -/
def Ax (v : V) (i : ι) : Prop := R.st v i ≠ 0

variable (H : RT p o) (hopp : IsPairing opp) (hL : Legal opp (gr p))
include H

theorem pos_step {v u : V} (h : p v = some u) : R.pos v = R.pos u + R.st v := by
  rw [R.st_eq h]; exact R.step u v (H.adj.2 (Or.inr h))

theorem st_root : R.st o = 0 := by simp [st, H.root]

include hL in
theorem st_single {v : V} (hv : v ≠ o) : ∃ i s, (s = 1 ∨ s = -1) ∧ R.st v = Pi.single i s := by
  obtain ⟨u, h⟩ := H.exists_parent hv
  have h' := H.adj.2 (Or.inr h)
  rw [R.st_eq h]
  exact (R.frame u).axis v h'.ne' (hL.ne_opp h')

include hL in
theorem exists_ax {v : V} (hv : v ≠ o) : ∃ i, R.Ax v i := by
  obtain ⟨i, s, hs, h⟩ := R.st_single H hL hv
  exact ⟨i, by rw [Ax, h]; rcases hs with rfl | rfl <;> simp⟩

theorem ax_ne {v : V} {i : ι} (h : R.Ax v i) : v ≠ o := fun e => by
  rw [Ax, e, R.st_root H] at h; exact h rfl

include hL in
theorem ax_unique {v : V} {i j : ι} (h : R.Ax v i) (h' : R.Ax v j) : i = j := by
  obtain ⟨k, s, hs, e⟩ := R.st_single H hL (R.ax_ne H h)
  have : ∀ l, R.Ax v l → l = k := fun l hl => by
    by_contra hne; rw [Ax, e, Pi.single_eq_of_ne hne] at hl; exact hl rfl
  rw [this i h, this j h']

include hL in
/-- Two edges with the same axis have equal or opposite steps. -/
theorem st_same {v w : V} {i : ι} (h : R.Ax v i) (h' : R.Ax w i) : R.st v = R.st w ∨ R.st v = - R.st w := by
  have key : ∀ v, R.Ax v i → R.st v = Pi.single i 1 ∨ R.st v = - Pi.single i 1 := fun v h => by
    obtain ⟨k, s, hs, e⟩ := R.st_single H hL (R.ax_ne H h)
    have : k = i := by
      by_contra hne; rw [Ax, e, Pi.single_eq_of_ne (Ne.symm hne)] at h; exact h rfl
    subst this
    rcases hs with rfl | rfl
    · exact Or.inl e
    · right; rw [e, Pi.single_neg]
  rcases key v h with a | a <;> rcases key w h' with b | b <;> rw [a, b] <;> simp

include hopp hL in
/-- Different coordinates: some edge separates. -/
theorem pos_ne {z w w' : V} {i : ι} (hz : R.Ax z i) (h : Le p z w) (h' : ¬ Le p z w') :
    R.pos w i ≠ R.pos w' i := by
  obtain ⟨y, hy⟩ := H.exists_parent (R.ax_ne H hz)
  obtain ⟨q, hq, -⟩ := H.isTree.existsUnique_path w' w
  intro e
  refine R.not_uses_of_pos_eq hopp hL q hq e ?_
  obtain ⟨d, hd, h1, h2⟩ := H.enter hy q h' h
  exact ⟨d, hd, by rw [h1, h2, ← R.st_eq hy]; exact hz⟩

open Classical in
theorem pos_sum (h0 : R.pos o = 0) (w : V) :
    R.pos w = ∑ z ∈ univ.filter (fun z => Le p z w), R.st z := by
  refine H.induct (P := fun w => R.pos w = ∑ z ∈ univ.filter (fun z => Le p z w), R.st z) ?_ ?_ w
  · have : (univ.filter fun z => Le p z o) = {o} := by
      ext z; simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
      exact ⟨le_of_none H.root, fun h => h ▸ Le.refl _⟩
    rw [this, Finset.sum_singleton, h0, R.st_root H]
  · intro v u h ih
    have : (univ.filter fun z => Le p z v) = insert v (univ.filter fun z => Le p z u) := by
      ext z; simp [le_iff h]
    rw [this, Finset.sum_insert (by simpa using H.not_le_parent h), ← ih, R.pos_step H h, add_comm]

theorem exists_sep (h0 : R.pos o = 0) {w w' : V} {i : ι} (h : R.pos w i ≠ R.pos w' i) :
    ∃ z, R.Ax z i ∧ (Le p z w ↔ ¬ Le p z w') := by
  classical
  by_contra hcon
  push Not at hcon
  refine h ?_
  rw [R.pos_sum H h0 w, R.pos_sum H h0 w', Finset.sum_apply, Finset.sum_apply, Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : R.Ax z i
  · have := hcon z hz
    by_cases a : Le p z w <;> by_cases b : Le p z w' <;> simp_all
  · have : R.st z i = 0 := by_contra hz
    simp [this]

include hopp hL in
theorem pos_ne_zero_iff (h0 : R.pos o = 0) {w : V} {i : ι} :
    R.pos w i ≠ 0 ↔ ∃ z, R.Ax z i ∧ Le p z w := by
  constructor
  · intro h
    obtain ⟨z, hz, h1⟩ := R.exists_sep H h0 (w := w) (w' := o) (i := i) (by simpa [h0] using h)
    refine ⟨z, hz, h1.2 fun h2 => R.ax_ne H hz (le_of_none H.root h2)⟩
  · rintro ⟨z, hz, h1⟩
    have := R.pos_ne H hopp hL hz h1 (w' := o) fun h2 => R.ax_ne H hz (le_of_none H.root h2)
    simpa [h0] using this

/-- The direction of `a` does not change while neither `a` nor its opposite is an ancestor. -/
theorem face_root (hopp : IsPairing opp) (a : V) (v : V) : ¬ Le p a v → ¬ Le p (opp a) v →
    R.face v a = R.face o a := by
  refine H.induct (P := fun v => ¬ Le p a v → ¬ Le p (opp a) v → R.face v a = R.face o a)
    (fun _ _ => rfl) ?_ v
  intro v u h ih h1 h2
  rw [le_iff h, not_or] at h1 h2
  rw [← ih h1.2 h2.2]
  exact R.face_step hopp (H.adj.2 (Or.inr h)) (fun e => h1.2 (e ▸ Le.refl _))
    (fun e => h2.2 (e ▸ Le.refl _)) h1.1 h2.1

/-- The step into a seed. -/
theorem st_seed (hopp : IsPairing opp) {v : V} (hv : v ≠ o) (hs : ¬ Le p (opp v) v) :
    R.st v = R.face o v := by
  obtain ⟨u, h⟩ := H.exists_parent hv
  rw [R.st_eq h]
  exact R.face_root H hopp v u (H.not_le_parent h) fun h' => hs (h'.trans (Le.parent h))

/-- Two seeds with the same axis are equal or opposite. -/
theorem seeds_eq (hopp : IsPairing opp) (hL : Legal opp (gr p)) {v w : V} {i : ι} (hv : R.Ax v i)
    (hw : R.Ax w i) (h1 : ¬ Le p (opp v) v) (h2 : ¬ Le p (opp w) w) : v = w ∨ v = opp w := by
  have a1 := R.st_seed H hopp (R.ax_ne H hv) h1
  have a2 := R.st_seed H hopp (R.ax_ne H hw) h2
  have n1 : v ≠ opp o := fun e => h1 (by rw [e, hopp.invol]; exact H.root_le _)
  rcases R.st_same H hL hv hw with h | h
  · rw [a1, a2] at h
    exact Or.inl ((R.frame o).inj _ _ (R.ax_ne H hv) n1 h)
  · rw [a1, a2, ← (R.frame o).neg] at h
    exact Or.inr ((R.frame o).inj _ _ (R.ax_ne H hv) n1 h)

include hL in
/-- The step into a copy equals an earlier step. -/
theorem st_copy (hopp : IsPairing opp) {v : V} (h : Le p (opp v) v) :
    ∃ z, p z = some (opp v) ∧ Le p z v ∧ z ≠ v ∧ R.st z = R.st v := by
  obtain ⟨z, hz, hzv⟩ := h.child (hopp.ne v)
  have hzne : z ≠ v := by
    rintro rfl
    exact hL.noOpp z (H.adj.2 (Or.inl hz))
  refine ⟨z, hz, hzv, hzne, ?_⟩
  have key : ∀ u, Le p z u → ¬ Le p v u → R.face u v = R.st z := by
    intro u hu
    induction hu with
    | refl =>
      intro _
      rw [R.st_eq hz]
      have := R.face_opp_back hopp (H.adj.2 (Or.inr hz))
      rwa [hopp.invol] at this
    | @tail a b hab hb ih =>
      intro hvb
      rw [le_iff hb, not_or] at hvb
      rw [← ih hvb.2]
      have hza : ¬ Le p a (opp v) := fun h' => H.not_le_parent hz (Le.trans hab h')
      refine R.face_step hopp (H.adj.2 (Or.inr hb)) (fun e => hvb.2 (e ▸ Le.refl _))
        (fun e => hza (e ▸ Le.refl _)) hvb.1 (fun e => ?_)
      exact H.not_le_parent hz (e ▸ (Le.trans hab (Le.parent hb)))
  have hvo : v ≠ o := by
    rintro rfl; exact hopp.ne _ (le_of_none H.root h)
  obtain ⟨u, hu⟩ := H.exists_parent hvo
  rw [R.st_eq hu, key u (((le_iff hu).1 hzv).resolve_left hzne) (H.not_le_parent hu)]

end Rolling
end CubeTiling
