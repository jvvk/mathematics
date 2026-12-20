import DescentMass
open Set MeasureTheory
noncomputable section
namespace Corner
variable {w : Pattern} {d H i a x : ℤ} {b : Bool} {n : ℕ}
def ascent (b : Bool) (d H a i : ℤ) (n : ℕ) := {w : Pattern |
  walk w d b (a+n) = walk w d b a+i ∧
  ∀ j, a < j → j ≤ a+n → walk w d b a < walk w d b j ∧ walk w d b j < walk w d b a+H}
lemma ascend_meas (b : Bool) (d H a i : ℤ) (n : ℕ) : MeasurableSet (ascent b d H a i n) := by
  have m := walk_meas b d
  simp only [ascent,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  refine (measurableSet_eq_fun (m _) ((m _).add measurable_const)).inter
    (MeasurableSet.iInter fun j => ?_)
  exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
    ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((measurableSet_lt (m a) (m j)).inter (measurableSet_lt (m j) ((m a).add measurable_const))))
lemma ascend_parity (hd : d=1 ∨ d= -1) (t : w ∈ ascent b d H a i n) :
    (n:ℤ)%2 = i%2 := by
  have j := walk_parity hd w b (a+n)
  have k := walk_parity hd w b a
  rw [t.1] at j; omega
lemma reflect_walk (w : Pattern) (b : Bool) (d y : ℤ) (hy : y%2 = 1) {j : ℤ} (hj : x ≤ j) :
    walk (pull (y,y) w) d b j - walk (pull (y,y) w) d b x =
      walk w d b (y-1-j) - walk w d b (y-1-x) := by
  apply difference_induction (g:=fun s => walk w d b (y-1-s)) hj
  intro t _ _
  have i : pull (y,y) w (b,t) = w (b,y-t) := by
    simp [pull,relabel,shift,hy]
  rw [walk_diff,show y-1-t=y-t-1 by omega, show y-1-(t-1)=y-t by omega]
  have f := walk_diff w d b (y-t)
  have m : dx (pull (y,y) w) b t = -dx w b (y-t) := by
    unfold dx; rw [i]; split_ifs <;> omega
  rw [m,mul_neg]; omega
lemma reversed_event (b : Bool) (d H a i : ℤ) (n : ℕ) (pn : (n:ℤ)%2=i%2) :
    let y := a+n+(a+i)+1
    ascent b d H a i n = pull (y,y) ⁻¹' fallAt b d H (a+i) i n := by
  intro y
  ext w
  let F := walk (pull (y,y) w) d b
  let G := walk w d b
  have y1 : y%2=1 := by unfold y; omega
  have t (j : ℤ) (hj : a+i ≤ j) :
      F j - F (a+i) = G (y-1-j)-G (a+n) := by
    have e := reflect_walk w b d y y1 hj
    rw [show y-1-(a+i)=a+n by unfold y; omega] at e
    exact e
  have e := t (a+i+n) (by omega)
  rw [show y-1-(a+i+n)=a by unfold y; omega] at e
  simp only [mem_preimage,fallAt,ascent,mem_ofPred_eq]
  unfold F G at *
  constructor
  · rintro ⟨m,g⟩
    refine ⟨by omega,?_⟩
    intro j jl jr
    have := t j jl
    have := g (y-1-j) (by unfold y; omega) (by unfold y; omega)
    omega
  · rintro ⟨m,g⟩
    refine ⟨by omega,?_⟩
    intro j jl jr
    have l : a+i ≤ y-1-j := by unfold y; omega
    have u := t (y-1-j) l
    rw [show y-1-(y-1-j)=j by omega] at u
    have := g _ l (by unfold y; omega)
    omega
theorem ascent_mass (p q : Bias) (hd : d=1 ∨ d= -1) (b : Bool) (H a i : ℤ) (n : ℕ) :
    (law p q).real (ascent b d H a i n) = (law p q).real (fallAt b d H (a+i) i n) := by
  by_cases u : (n:ℤ)%2 = i%2
  · rw [reversed_event b d H a i n u]
    unfold Measure.real
    rw [←Measure.map_apply (pull_meas _) (fallAt_meas ..),law_pull]
  · have e : ascent b d H a i n = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => u (ascend_parity hd h)
    have f : fallAt b d H (a+i) i n = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => u (fall_parity hd h)
    rw [e,f]
#print axioms ascent_mass
end Corner
