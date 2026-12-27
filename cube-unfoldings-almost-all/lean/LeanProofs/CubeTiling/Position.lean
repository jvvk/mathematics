import LeanProofs.CubeTiling.Geometry

/-!
# Steps along paths (Lemma 2.1)

* `Rolling.face_const`: the direction faced by a facet does not change while the cube rests on
  neither it nor its opposite.
* `Rolling.mono`: on a path, all steps along one axis have the same sign; if the net displacement
  along an axis is zero then the axis was not used at all.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open SimpleGraph

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {opp : V → V} {T : SimpleGraph V}

namespace Rolling
variable (R : Rolling opp T ι)

theorem face_back {u v : V} (h : T.Adj u v) : R.face v u = - R.face u v := by
  rw [R.roll u v h]; simp [turn]

theorem face_opp_back (hopp : IsPairing opp) {u v : V} (h : T.Adj u v) :
    R.face v (opp u) = R.face u v := by
  rw [R.roll u v h]; simp [turn, hopp.ne u]

theorem face_step (hopp : IsPairing opp) {u v a : V} (h : T.Adj u v) (h1 : a ≠ u)
    (h2 : opp a ≠ u) (h3 : a ≠ v) (h4 : opp a ≠ v) : R.face v a = R.face u a := by
  have e1 : a ≠ opp u := fun e => h2 (by rw [e, hopp.invol])
  have e2 : a ≠ opp v := fun e => h4 (by rw [e, hopp.invol])
  rw [R.roll u v h]; simp [turn, h1, e1, h3, e2]

/-- A facet keeps its direction while neither it nor its opposite is visited. -/
theorem face_const (hopp : IsPairing opp) {a : V} {u v : V} (p : T.Walk u v)
    (h1 : a ∉ p.support) (h2 : opp a ∉ p.support) : R.face v a = R.face u a := by
  induction p with
  | nil => rfl
  | @cons u w v h p ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at h1 h2
    rw [ih h1.2 h2.2]
    refine R.face_step hopp h h1.1 h2.1 ?_ ?_
    · rintro rfl; exact h1.2 p.start_mem_support
    · intro e; exact h2.2 (e ▸ p.start_mem_support)

/-- The axis `i` is used by a step of the walk. -/
def Uses {u v : V} (p : T.Walk u v) (i : ι) : Prop :=
  ∃ d ∈ p.darts, R.face d.fst d.snd i ≠ 0

/-- **Lemma 2.1(1)**, in the form of an invariant: after a path from `u` to `v`, either the axis `i`
has not been used, or the displacement along `i` is positive (negative) and the facet that now
faces the negative (positive) direction of `i` has been visited before. -/
theorem mono (hopp : IsPairing opp) (hT : Legal opp T) {u v : V} (p : T.Walk u v) (hp : p.IsPath)
    (i : ι) :
    (R.pos v i = R.pos u i ∧ ¬ R.Uses p i) ∨
    (R.pos u i < R.pos v i ∧ ∃ a ∈ p.support, a ≠ v ∧ R.face v a = - Pi.single i 1) ∨
    (R.pos v i < R.pos u i ∧ ∃ a ∈ p.support, a ≠ v ∧ R.face v a = Pi.single i 1) := by
  induction p using Walk.concatRec with
  | Hnil => left; exact ⟨rfl, by simp [Uses]⟩
  | @Hconcat u v w p h ih =>
    obtain ⟨hp', hw⟩ := (Walk.isPath_concat h).1 hp
    have hstep : R.pos w i = R.pos v i + R.face v w i := by rw [R.step v w h]; rfl
    obtain ⟨j, s, hs, hj⟩ := (R.frame v).axis w h.ne' (hT.ne_opp h)
    have hv : v ∈ (p.concat h).support := by simp [Walk.support_concat]
    have hsub : ∀ a ∈ p.support, a ∈ (p.concat h).support := by
      intro a ha; simp [Walk.support_concat, ha]
    by_cases hij : i = j
    · subst hij
      rw [hj, Pi.single_eq_same] at hstep
      rcases hs with rfl | rfl
      · right; left
        refine ⟨?_, v, hv, h.ne, by rw [R.face_back h, hj]⟩
        rcases ih hp' with h0 | h0 | ⟨_, a, ha, hav, hf⟩
        · omega
        · omega
        · exfalso
          have := (R.frame v).inj w a h.ne' (hT.ne_opp h) (by rw [hj, hf])
          exact hw (this ▸ ha)
      · right; right
        refine ⟨?_, v, hv, h.ne, by rw [R.face_back h, hj, Pi.single_neg, neg_neg]⟩
        rcases ih hp' with h0 | ⟨_, a, ha, hav, hf⟩ | h0
        · omega
        · exfalso
          have := (R.frame v).inj w a h.ne' (hT.ne_opp h) (by rw [hj, hf, Pi.single_neg])
          exact hw (this ▸ ha)
        · omega
    · have h0 : R.face v w i = 0 := by rw [hj, Pi.single_eq_of_ne hij]
      rw [h0, add_zero] at hstep
      have keep : ∀ a ∈ p.support, a ≠ v → ∀ x : ι → ℤ, x i ≠ 0 → R.face v a = x →
          R.face w a = x := by
        intro a ha hav x hx hf
        rw [R.face_step hopp h hav, hf]
        · intro e
          have : a = opp v := by rw [← e, hopp.invol]
          rw [this, (R.frame v).neg, (R.frame v).self] at hf
          exact hx (by rw [← hf]; simp)
        · rintro rfl; exact hw ha
        · intro e
          have : a = opp w := by rw [← e, hopp.invol]
          rw [this, (R.frame v).neg] at hf
          exact hx (by rw [← hf]; simp [h0])
      rcases ih hp' with ⟨h1, h2⟩ | ⟨h1, a, ha, hav, hf⟩ | ⟨h1, a, ha, hav, hf⟩
      · left
        refine ⟨by omega, ?_⟩
        rintro ⟨d, hd, hdi⟩
        rw [Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact h2 ⟨d, hd, hdi⟩
        · exact hdi h0
      · right; left
        exact ⟨by omega, a, hsub a ha, fun e => hw (e ▸ ha),
          keep a ha hav _ (by simp) hf⟩
      · right; right
        exact ⟨by omega, a, hsub a ha, fun e => hw (e ▸ ha),
          keep a ha hav _ (by simp) hf⟩

/-- If the displacement along `i` vanishes then no step of the path is along `i`. -/
theorem not_uses_of_pos_eq (hopp : IsPairing opp) (hT : Legal opp T) {u v : V} (p : T.Walk u v)
    (hp : p.IsPath) {i : ι} (h : R.pos v i = R.pos u i) : ¬ R.Uses p i := by
  rcases R.mono hopp hT p hp i with h1 | h1 | h1
  · exact h1.2
  · exact absurd h (by omega)
  · exact absurd h (by omega)

/-- The displacement along `i` is at most the number of steps along `i`. -/
theorem abs_pos_sub_le {u v : V} (p : T.Walk u v) (i : ι) (hT : Legal opp T) :
    |R.pos v i - R.pos u i| ≤ (p.darts.countP fun d => R.face d.fst d.snd i ≠ 0 : ℕ) := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    obtain ⟨j, s, hs, hj⟩ := (R.frame u).axis w h.ne' (hT.ne_opp h)
    have hstep : R.pos w i = R.pos u i + R.face u w i := by rw [R.step u w h]; rfl
    rw [Walk.darts_cons, List.countP_cons]
    have habs : |R.face u w i| ≤ if R.face u w i ≠ 0 then 1 else 0 := by
      rw [hj]
      by_cases e : i = j
      · subst e; rcases hs with rfl | rfl <;> simp
      · simp [Pi.single_eq_of_ne e]
    have e : R.pos v i - R.pos u i = (R.pos v i - R.pos w i) + R.face u w i := by rw [hstep]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    push_cast
    refine add_le_add ih (habs.trans ?_)
    split_ifs <;> simp_all

end Rolling

end CubeTiling
