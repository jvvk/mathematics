import AtomSums
open Set MeasureTheory
noncomputable section
namespace Corner.Duration
variable {w : Pattern} {b : Bool} {a d H : ℤ}
lemma crest_at (hh : 0 < H) (t : ℕ) :
    w ∈ crest b d H a t ↔ ∃ j, a+1 ≤ j ∧ j ≤ a+1+(t:ℤ) ∧ walk w d b a+H ≤ walk w d b j ∧
        ∀ k, a+1 ≤ k → k < j → walk w d b a < walk w d b k := by
  rw [←advance_iff hh,gain_step,add_sub_cancel_left]; rfl
lemma first_diff (hd : d=1 ∨ d= -1) (hh : 0 < H) (b : Bool) (a : ℤ) (t : ℕ) :
    first b d H a (t+2) = crest b d H a (t+1) \ crest b d H a t := by
  ext w
  constructor
  · intro k
    exact ⟨(before_iff hh k _).mpr (by omega),mt (before_iff hh k _).mp (by omega)⟩
  rintro ⟨m,u⟩
  obtain ⟨j,l,r,e,g⟩ := (crest_at hh _).mp m
  have v : j=a+↑(t+2) := by
    by_contra! z
    exact u ((crest_at hh _).mpr ⟨j,l,by omega,e,g⟩)
  have f (x : ℤ) (s : a<x) (y : x<j) : walk w d b x < walk w d b a+H := by
    by_contra! z
    exact u ((crest_at hh _).mpr ⟨x,by omega,by omega,z,fun k i o => g k i (by omega)⟩)
  have k := f (j-1) (by omega) (by omega)
  have h := walk_step hd w b j
  refine ⟨by rw [←v]; omega,?_⟩
  intro x i s
  exact ⟨g x (by omega) (by omega),f x i (by omega)⟩
lemma real_crest (p q : Bias) (hd : d=1 ∨ d= -1) (hh : 0 < H) (b : Bool) (a : ℤ) (t : ℕ) :
    (law p q).real (crest b d H a t) =
    effective p q b d a * success (effective p q b d a) H t 1 := by
  simpa [Pins.area,Pins.blank] using crest_mass p q hd hh t (s:=Pins.blank)
    (b:=b) (a:=a) (by simp [ahead,Pins.blank])
theorem first_mass (p q : Bias) (hd : d=1 ∨ d= -1) (hh : 0 < H) (b : Bool) (a : ℤ) (t : ℕ) :
    (law p q).real (first b d H a (t+2)) =
    effective p q b d a * atom (effective p q b d a) H (t+1) 1 := by
  have m : MeasurableSet (crest b d H a t) := by
    have e : crest b d H a t = {w : Pattern | ∃ j, a+1 ≤ j ∧ j ≤ a+1+(t:ℤ) ∧
        walk w d b a+H ≤ walk w d b j ∧
        ∀ k, a+1 ≤ k → k < j → walk w d b a < walk w d b k} :=
      Set.ext fun _ => crest_at hh _
    rw [e]
    simp only [ofPred_exists,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
    exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((measurableSet_le ((walk_meas b d a).add measurable_const)
      (walk_meas b d j)).inter (MeasurableSet.iInter fun k => (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union (measurableSet_lt (walk_meas b d a) (walk_meas b d k))))))
  have e : crest b d H a t ⊆ crest b d H a (t+1) := fun _ h => advance_inc b d H _ _ t h
  rw [first_diff hd hh,measureReal_sdiff e m,real_crest p q hd hh,real_crest p q hd hh,
    atom_inc hh]
  ring
#print axioms first_mass
end Corner.Duration

