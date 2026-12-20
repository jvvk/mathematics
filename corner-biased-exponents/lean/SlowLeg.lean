import FirstLaw
import FastClimb
open MeasureTheory Set
noncomputable section
namespace Corner.Duration
variable {b : Bool} {d H a : ℤ} {t : ℕ}
def early (b : Bool) (d H a : ℤ) (t : ℕ) :=
  ⋃ n : Fin (t+2), first b d H a n
def slow (b : Bool) (d H a : ℤ) (t : ℕ) :=
  excursionEvent b d H a \ early b d H a t
lemma early_meas (b : Bool) (d H a : ℤ) (t : ℕ) : MeasurableSet (early b d H a t) :=
  MeasurableSet.iUnion fun _ => first_meas ..
lemma slow_meas (b : Bool) (d H a : ℤ) (t : ℕ) : MeasurableSet (slow b d H a t) :=
  (excursion_meas ..).diff (early_meas ..)
lemma slow_dep (b : Bool) (d H a : ℤ) (t : ℕ) : depends (slow b d H a t) (band b) := by
  intro w v e
  simp only [slow,early,mem_sdiff,mem_iUnion,first,mem_ofPred_eq,walk_band e d,axis_dep b d H a w v e]
lemma slow_length {w : Pattern} (hh : 0 < H) (k : w ∈ slow b d H a t)
    {c : ℤ} (e : Exc (walk w d b) a c H) : a+↑t+1<c := by
  obtain ⟨n,u,l⟩ := first_of_exc hh e
  by_contra! g
  exact k.2 (mem_iUnion.mpr ⟨⟨n,by omega⟩,u⟩)
lemma early_bound (p q : Bias) (b : Bool) (a : ℤ) (t : ℕ)
    (hd : d=1 ∨ d= -1) (hh : 0 < H) :
    (law p q).real (early b d H a t) ≤
      effective p q b d a * success (effective p q b d a) H t 1 := by
  have u : early b d H a t ⊆ crest b d H a t := by
    intro w hw
    obtain ⟨n,k⟩ := mem_iUnion.mp hw
    exact (before_iff hh k t).mpr (by omega)
  have e := crest_mass p q hd hh t (s:=Pins.blank) (b:=b) (a:=a) (by simp [ahead,Pins.blank])
  simpa [Pins.area,Pins.blank] using (measureReal_mono (μ:=law p q)
    (inter_subset_inter_left Pins.blank.area u)).trans_eq e
theorem slow_formula (p q : Bias) (b : Bool) (a : ℤ) (t : ℕ)
    (hd : d=1 ∨ d= -1) (hh : 0 < H) :
    (law p q).real (slow b d H a t) =
    excursionMass (effective p q b d a) H -
    (law p q).real (early b d H a t) * ruin (effective p q b d a) (H+1) H := by
  let D (n : Fin (t+2)) := first b d H a n
  let E := excursionEvent b d H a
  have dis {i j : Fin (t+2)} (ne : i≠j) : Disjoint (D i) (D j) :=
    Set.disjoint_left.mpr fun _ u v => ne (Fin.ext (first_unique hh u v))
  have x := event_sum p q (E:=D) (fun _ => first_meas ..) (fun _ _ ne => dis ne)
  have y := event_sum p q (E:=fun n => D n ∩ E)
    (fun _ => (first_meas ..).inter (excursion_meas ..))
    (fun _ _ ne => (dis ne).mono inter_subset_left inter_subset_left)
  rw [←iUnion_inter] at y
  have v := (x.mul_right (ruin (effective p q b d a) (H+1) H)).congr_fun
    (g:=fun n => (law p q).real (D n ∩ E)) (fun n => first_factor p q b a n hd hh)
  have z : slow b d H a t = E \ (early b d H a t ∩ E) := by unfold slow E; ext; simp
  rw [z,measureReal_sdiff inter_subset_right ((early_meas ..).inter (excursion_meas ..)),
    show (law p q).real (early b d H a t ∩ E) = _ from y.unique v]
  rw [excursion_probability p q hd hh]
  rfl
#print axioms slow_formula
end Corner.Duration

