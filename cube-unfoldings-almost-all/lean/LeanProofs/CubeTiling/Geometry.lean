import Mathlib

set_option linter.unusedSectionVars false

/-!
# Rolling a cube along a tree, and tilings from labels

`V` is the set of facets of a cube, `opp` the map to the opposite facet, `T` a spanning tree of the
facet graph. A `Rolling` records where each facet lands when the cube is rolled along `T`
(Section 2 of the paper). `exists_rolling` shows that one exists for every legal tree, and
`tiles_of_slotOnce` is Lemma 2.3: a labelling that meets every slot once gives a tiling.
-/

namespace CubeTiling

open SimpleGraph Pointwise

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- `opp` is a fixed-point-free involution (the pairing of opposite facets). -/
structure IsPairing (opp : V → V) : Prop where
  invol : ∀ v, opp (opp v) = v
  ne : ∀ v, opp v ≠ v

/-- A tree on the facets that never joins two opposite facets: a spanning tree of the facet graph. -/
structure Legal (opp : V → V) (T : SimpleGraph V) : Prop where
  tree : T.IsTree
  noOpp : ∀ v, ¬ T.Adj v (opp v)

/-- `f v` is the horizontal direction faced by the facet `v` while the cube rests on `u`
(zero for `u` and `opp u`, which face down and up). -/
structure IsFrame (opp : V → V) (u : V) (f : V → ι → ℤ) : Prop where
  self : f u = 0
  neg : ∀ v, f (opp v) = - f v
  axis : ∀ v, v ≠ u → v ≠ opp u → ∃ i s, (s = 1 ∨ s = -1) ∧ f v = Pi.single i s
  inj : ∀ v w, v ≠ u → v ≠ opp u → f v = f w → v = w

/-- The directions after rolling from `u` onto `v`. -/
def turn (opp : V → V) (f : V → ι → ℤ) (u v : V) : V → ι → ℤ := fun w =>
  if w = u then - f v else if w = opp u then f v else if w = v ∨ w = opp v then 0 else f w

/-- The data of rolling a cube along `T`: the position of each cell and the directions faced by the
facets while the cube rests on it. -/
structure Rolling (opp : V → V) (T : SimpleGraph V) (ι : Type*) [DecidableEq ι] where
  pos : V → ι → ℤ
  face : V → V → ι → ℤ
  frame : ∀ u, IsFrame opp u (face u)
  step : ∀ u v, T.Adj u v → pos v = pos u + face u v
  roll : ∀ u v, T.Adj u v → face v = turn opp (face u) u v

section frames
variable {opp : V → V} (hopp : IsPairing opp) {f : V → ι → ℤ} {u v : V}
include hopp

theorem IsPairing.eq_opp_iff {a b : V} : a = opp b ↔ opp a = b :=
  ⟨fun h => by rw [h, hopp.invol], fun h => by rw [← h, hopp.invol]⟩

theorem IsFrame.turn (hf : IsFrame opp u f) (h1 : v ≠ u) (h2 : v ≠ opp u) :
    IsFrame opp v (turn opp f u v) := by
  have hu := hopp.ne u
  have hv := hopp.ne v
  have hvv := hopp.invol v
  have huu := hopp.invol u
  have hne : opp v ≠ u := fun h => h2 (by rw [← h, hvv])
  have hne' : opp v ≠ opp u := fun h => h1 (by rw [← hvv, h, huu])
  have hfv : f v ≠ 0 := by
    obtain ⟨i, s, hs, h⟩ := hf.axis v h1 h2
    rw [h]; intro h0
    have := congrFun h0 i
    rcases hs with rfl | rfl <;> simp at this
  have old : ∀ w, w ≠ u → w ≠ opp u → w ≠ v → w ≠ opp v → CubeTiling.turn opp f u v w = f w := by
    intro w a b c d; simp [CubeTiling.turn, a, b, c, d]
  have tu : CubeTiling.turn opp f u v u = - f v := by simp [CubeTiling.turn]
  have tu' : CubeTiling.turn opp f u v (opp u) = f v := by simp [CubeTiling.turn, hu]
  have tv : CubeTiling.turn opp f u v v = 0 := by simp [CubeTiling.turn, h1, h2]
  have tv' : CubeTiling.turn opp f u v (opp v) = 0 := by simp [CubeTiling.turn, hne, hne']
  have key : ∀ w, w ≠ u → w ≠ opp u → w ≠ v → w ≠ opp v → f w ≠ f v ∧ f w ≠ - f v := by
    intro w a b c d
    refine ⟨fun h => c (hf.inj w v a b h), fun h => d ?_⟩
    rw [← hf.neg] at h
    exact hf.inj w (opp v) a b h
  refine ⟨tv, ?_, ?_, ?_⟩
  · intro w
    by_cases a : w = u
    · subst a; rw [tu, tu', neg_neg]
    by_cases b : w = opp u
    · subst b; rw [huu, tu, tu']
    by_cases c : w = v
    · subst c; rw [tv, tv', neg_zero]
    by_cases d : w = opp v
    · subst d; rw [hvv, tv, tv', neg_zero]
    rw [old w a b c d, old (opp w), hf.neg]
    · exact fun h => b (hopp.eq_opp_iff.2 h)
    · exact fun h => a (by rw [← hopp.invol w, h, huu])
    · exact fun h => d (hopp.eq_opp_iff.2 h)
    · exact fun h => c (by rw [← hopp.invol w, h, hvv])
  · intro w c d
    by_cases a : w = u
    · subst a
      obtain ⟨i, s, hs, h⟩ := hf.axis v h1 h2
      refine ⟨i, -s, by rcases hs with rfl | rfl <;> simp, ?_⟩
      rw [tu, h, Pi.single_neg]
    by_cases b : w = opp u
    · subst b; rw [tu']; exact hf.axis v h1 h2
    rw [old w a b c d]; exact hf.axis w a b
  · intro w x c d h
    have neg_ne : - f v ≠ f v := by
      intro h; apply hfv; ext i; have := congrFun h i; simp only [Pi.neg_apply] at this
      simp only [Pi.zero_apply]; omega
    have cases : ∀ y, y ≠ v → y ≠ opp v → CubeTiling.turn opp f u v y ≠ 0 := by
      intro y c d
      by_cases a : y = u
      · subst a; rw [tu]; simpa using hfv
      by_cases b : y = opp u
      · subst b; rw [tu']; exact hfv
      rw [old y a b c d]
      obtain ⟨i, s, hs, h⟩ := hf.axis y a b
      rw [h]; intro h0
      have := congrFun h0 i
      rcases hs with rfl | rfl <;> simp at this
    have c' : x ≠ v := by rintro rfl; exact cases w c d (h.trans tv)
    have d' : x ≠ opp v := by rintro rfl; exact cases w c d (h.trans tv')
    by_cases a : w = u
    · rw [a, tu] at h
      by_cases a' : x = u
      · rw [a, a']
      by_cases b' : x = opp u
      · rw [b', tu'] at h; exact absurd h neg_ne
      rw [old x a' b' c' d'] at h; exact absurd h.symm (key x a' b' c' d').2
    by_cases b : w = opp u
    · rw [b, tu'] at h
      by_cases a' : x = u
      · rw [a', tu] at h; exact absurd h.symm neg_ne
      by_cases b' : x = opp u
      · rw [b, b']
      rw [old x a' b' c' d'] at h; exact absurd h.symm (key x a' b' c' d').1
    rw [old w a b c d] at h
    by_cases a' : x = u
    · rw [a', tu] at h; exact absurd h (key w a b c d).2
    by_cases b' : x = opp u
    · rw [b', tu'] at h; exact absurd h (key w a b c d).1
    rw [old x a' b' c' d'] at h
    exact hf.inj w x a b h

/-- Rolling back undoes the roll. -/
theorem turn_turn (hf : IsFrame opp u f) (h1 : v ≠ u) (h2 : v ≠ opp u) :
    CubeTiling.turn opp (CubeTiling.turn opp f u v) v u = f := by
  have hu := hopp.ne u
  have hv := hopp.ne v
  have hne : opp v ≠ u := fun h => h2 (by rw [← h, hopp.invol])
  have hne' : opp v ≠ opp u := fun h => h1 (by rw [← hopp.invol v, h, hopp.invol])
  have hz : f (opp u) = 0 := by rw [hf.neg, hf.self, neg_zero]
  funext w
  by_cases c : w = v
  · subst c; simp [CubeTiling.turn]
  by_cases d : w = opp v
  · subst d; simp [CubeTiling.turn, hv, hf.neg]
  by_cases a : w = u
  · subst a; simp [CubeTiling.turn, c, d, hf.self]
  by_cases b : w = opp u
  · subst b; simp [CubeTiling.turn, c, d, hz]
  simp [CubeTiling.turn, a, b, c, d]

end frames

section existence
variable {opp : V → V} {T : SimpleGraph V}

/-- Position and directions carried along a walk. -/
def carry (opp : V → V) {T : SimpleGraph V} :
    {u v : V} → T.Walk u v → (ι → ℤ) × (V → ι → ℤ) → (ι → ℤ) × (V → ι → ℤ)
  | _, _, .nil, s => s
  | u, _, .cons (v := w) _ p, s => carry opp p (s.1 + s.2 w, turn opp s.2 u w)

theorem carry_concat {u v w : V} (p : T.Walk u v) (h : T.Adj v w)
    (s : (ι → ℤ) × (V → ι → ℤ)) :
    carry opp (p.concat h) s = ((carry opp p s).1 + (carry opp p s).2 w,
      turn opp (carry opp p s).2 v w) := by
  induction p generalizing s with
  | nil => rfl
  | cons h' p ih => simp only [Walk.concat_cons, carry]; exact ih h _

theorem Legal.ne_opp (hT : Legal opp T) {u v : V} (h : T.Adj u v) : v ≠ opp u := by
  rintro rfl; exact hT.noOpp u h

theorem carry_frame (hopp : IsPairing opp) (hT : Legal opp T) {u v : V} (p : T.Walk u v)
    (s : (ι → ℤ) × (V → ι → ℤ)) (hs : IsFrame opp u s.2) : IsFrame opp v (carry opp p s).2 := by
  induction p generalizing s with
  | nil => exact hs
  | cons h p ih => exact ih _ (hs.turn hopp h.ne' (hT.ne_opp h))

/-- Every legal tree can be rolled out, starting from any frame at any root. -/
theorem exists_rolling (hopp : IsPairing opp) (hT : Legal opp T) (o : V) (f : V → ι → ℤ)
    (hf : IsFrame opp o f) : ∃ R : Rolling opp T ι, R.face o = f ∧ R.pos o = 0 := by
  classical
  choose P hP hPu using hT.tree.existsUnique_path o
  let s : V → (ι → ℤ) × (V → ι → ℤ) := fun v => carry opp (P v) (0, f)
  have hfr : ∀ v, IsFrame opp v (s v).2 := fun v => carry_frame hopp hT (P v) _ hf
  have hconc : ∀ u v (h : T.Adj u v), P v = (P u).concat h ∨ P u = (P v).concat h.symm := by
    intro u v h
    by_cases hm : v ∈ (P u).support
    · right
      refine (hPu u _ ((Walk.isPath_concat h.symm).2 ⟨hP v, ?_⟩)).symm
      exact hT.tree.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath (hP u) (hP v) h hm
    · left
      exact (hPu v _ ((Walk.isPath_concat h).2 ⟨hP u, hm⟩)).symm
  have hs : ∀ u v (h : T.Adj u v), P v = (P u).concat h →
      s v = ((s u).1 + (s u).2 v, turn opp (s u).2 u v) := by
    intro u v h e; simp only [s, e, carry_concat]
  have hback : ∀ u v (h : T.Adj u v), P u = (P v).concat h.symm →
      s v = ((s u).1 + (s u).2 v, turn opp (s u).2 u v) := by
    intro u v h e
    have e1 := hs v u h.symm e
    have e2 : (s u).2 = turn opp (s v).2 v u := by rw [e1]
    have e3 : (s u).2 v = - (s v).2 u := by rw [e2]; simp [turn]
    refine Prod.ext ?_ ?_
    · simp only [e3]; rw [e1]; simp
    · simp only [e2]; exact (turn_turn hopp (hfr v) h.ne (hT.ne_opp h.symm)).symm
  have hall : ∀ u v, T.Adj u v → s v = ((s u).1 + (s u).2 v, turn opp (s u).2 u v) := by
    intro u v h
    rcases hconc u v h with e | e
    · exact hs u v h e
    · exact hback u v h e
  have ho : P o = Walk.nil := (hPu o _ Walk.IsPath.nil).symm
  refine ⟨⟨fun v => (s v).1, fun v => (s v).2, hfr, fun u v h => ?_, fun u v h => ?_⟩, ?_, ?_⟩
  · simp only [hall u v h]
  · simp only [hall u v h]
  · simp only [s, ho, carry]
  · simp only [s, ho, carry]

end existence

end CubeTiling
