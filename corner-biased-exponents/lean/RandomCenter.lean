import Swing
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def levelDiff (w : Pattern) (b : Bool) (x y : ℤ) :=
  altitude w b (2*y)-altitude w b (2*x)
lemma diff_in (b : Bool) {x y l r : ℤ} (u : l ≤ x) (v : x ≤ r) (a : l ≤ y) (c : y ≤ r)
    {w w' : Pattern} (k : EqOn w w' (segment b l r)) :
    levelDiff w b x y=levelDiff w' b x y := by
  have e := shift_diff k (j:=2*x) (by omega) (by omega)
  have f := shift_diff k (j:=2*y) (by omega) (by omega)
  unfold levelDiff; omega
lemma diff_meas (b : Bool) (x y : ℤ) : Measurable (fun w => levelDiff w b x y) :=
  (altitude_meas ..).sub (altitude_meas ..)
def center (b : Bool) (x y i j : ℤ) (D : ℝ) :=
  {w : Pattern | ((levelDiff w (!b) i j:ℝ) + levelDiff w b x y)^2 ≤ D}
lemma center_meas (b : Bool) (x y i j : ℤ) (D : ℝ) : MeasurableSet (center b x y i j D) :=
  (measurable_of_countable (fun z : ℤ × ℤ => ((z.1:ℝ)+z.2)^2) |>.comp
    ((diff_meas (!b) i j).prodMk (diff_meas b x y))) measurableSet_Iic
lemma diff_axis (b : Bool) (x y : ℤ) {w v : Pattern} (e : EqOn w v (band b)) :
    levelDiff w b x y = levelDiff v b x y :=
  diff_in b (min_le_left x y) (le_max_left x y) (min_le_right ..) (le_max_right ..)
    (e.mono fun _ h => h.1)
theorem center_bound (p q : Bias) (b : Bool) (x y i j : ℤ) (u : x ≤ y) {D : ℝ} (hd : 128 ≤ D) :
    (law p q).real (center b x y i j D) ≤ 2 / smooth (rate p q b) D (y-x).toNat := by
  let L (k : ℤ) := {w : Pattern | levelDiff w (!b) i j = k}
  let R (k : ℤ) := {w : Pattern | ((k:ℝ) + levelDiff w b x y)^2 ≤ D}
  have ml (k : ℤ) : MeasurableSet (L k) := measurableSet_eq_fun (diff_meas ..) measurable_const
  have mr (k : ℤ) : MeasurableSet (R k) :=
    (measurable_of_countable (fun z : ℤ => ((k:ℝ)+z)^2) |>.comp (diff_meas b x y)) measurableSet_Iic
  have dis {k l : ℤ} (e : k ≠ l) : Disjoint (L k) (L l) :=
    Set.disjoint_left.mpr fun w a c => e ((show levelDiff w (!b) i j=k from a).symm.trans c)
  have a := event_sum p q ml (fun _ _ e => dis e)
  have c := event_sum p q (E:=fun k => L k ∩ R k) (fun k => (ml k).inter (mr k))
    (fun _ _ e => (dis e).mono inter_subset_left inter_subset_left)
  have l : (⋃ k, L k) = univ := by ext; simp [L]
  have r : (⋃ k, L k ∩ R k) = center b x y i j D := by ext; simp [L,R,center]
  rw [l,probReal_univ] at a
  rw [r] at c
  have t := a.mul_right (2 / smooth (rate p q b) D (y-x).toNat)
  rw [one_mul] at t
  refine hasSum_le (fun k => ?_) c t
  have d : Disjoint (band (!b)) (band b) := by
    apply Set.disjoint_left.mpr; intro l a t
    have : (!b)=b := (show l.1=(!b) from a).symm.trans t
    cases b <;> contradiction
  have kl : depends (L k) (band (!b)) := fun _ _ e => by simp only [L,mem_ofPred_eq,diff_axis _ i j e]
  have kr : depends (R k) (band b) := fun _ _ e => by simp only [R,mem_ofPred_eq,diff_axis _ x y e]
  rw [disjoint_factor p q (ml k) (mr k) kl kr d]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have z := interval_bound p q b (x:=2*x) (by omega) (y-x).toNat k hd
  unfold narrow at z
  rw [show 2*x+2*↑(y-x).toNat=2*y by omega] at z
  simpa only [R,levelDiff,Int.cast_sub] using z
#print axioms center_bound
end Corner.Bands

