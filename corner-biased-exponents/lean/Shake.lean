import Oscillation
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def strip (b : Bool) (x y : ℤ) : Set Line := {i | i.1=b ∧ x < i.2 ∧ i.2 ≤ y}
lemma shift_diff {w v : Pattern} {b : Bool} {x y : ℤ} (e : EqOn w v (strip b x y))
    {j : ℤ} (l : x ≤ j) (u : j ≤ y) :
    altitude w b j - altitude w b x = altitude v b j - altitude v b x := by
  simpa only [walk,one_mul] using walk_on (b:=b) (w:=w) (v:=v) l 1
    (fun z k r => e (show (b,z) ∈ strip b x y from ⟨rfl,k,r.trans u⟩))
lemma hit_dep (b : Bool) (x : ℤ) (t : ℕ) (s R : ℝ) :
    depends (hit b x t s R) (strip b x (x+2*t)) := by
  intro w v e
  simp only [hit,mem_ofPred_eq]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have k := shift_diff e (j:=x+2*j) (by omega) (by omega)
  rw [←Int.cast_sub,k,Int.cast_sub]
lemma hit_bound (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0) (t : ℕ) {s : ℝ}
    (h : |2*s| ≤ 1) (R : ℝ) :
    (law p q).real (hit b x t s R) ≤ Real.exp (8*s^2*t - R) := by
  have k := peak_cap (p:=p) (q:=q) (hit_meas b x t s R) h t e (b:=b) (r:=Pins.blank)
    (by simp [ahead,Pins.blank]) 0 R (fun w j _ => by simpa only [hit,mem_ofPred_eq,zero_add] using j)
  simpa [Cap,Pins.blank,Pins.area,mg,Real.exp_sub] using k
def shaking (b : Bool) (x : ℤ) (t : ℕ) (s : ℝ) (m : ℕ) :=
  hit b x t (2*s) (2*m) ∪ hit b x t (-(2*s)) (2*m)
lemma shake_meas (b : Bool) (x : ℤ) (t : ℕ) (s : ℝ) (m : ℕ) :
    MeasurableSet (shaking b x t s m) :=
  (hit_meas ..).union (hit_meas ..)
lemma shake_tail (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0) {t : ℕ} {s : ℝ}
    (h : |4*s| ≤ 1) (g : s^2*t ≤ 1) (m : ℕ) :
    (law p q).real (shaking b x t s m) ≤ 2 * Real.exp (32-2*m) := by
  have u := hit_bound p q b e t (s:=2*s) (by rw [show 2*(2*s)=4*s by ring]; exact h) (2*m)
  have v := hit_bound p q b e t (s:=-(2*s)) (by rw [show 2* -(2*s)= -(4*s) by ring,abs_neg]; exact h) (2*m)
  unfold shaking; rw [two_mul (Real.exp _)]
  apply (measureReal_union_le _ _).trans
  exact add_le_add (u.trans (Real.exp_le_exp.mpr (by linarith)))
    (v.trans (Real.exp_le_exp.mpr (by linarith)))
def load (b : Bool) (x : ℤ) (t : ℕ) (s : ℝ) (w : Pattern) : ℝ≥0∞ :=
  ∑' m : ℕ, (shaking b x t s m).indicator (fun _ => ENNReal.ofReal (Real.exp (m+1))) w
def ceilingCost := 2 * Real.exp 33 * (1-Real.exp (-1))⁻¹
lemma ceiling_pos : 0 < ceilingCost := by
  have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  unfold ceilingCost; positivity
lemma load_bound (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0) {t : ℕ} {s : ℝ}
    (h : |4*s| ≤ 1) (g : s^2*t ≤ 1) :
    (∫⁻ w, load b x t s w ∂law p q) ≤ ENNReal.ofReal ceilingCost := by
  have l := (hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left (2*Real.exp 33)
  unfold load ceilingCost
  rw [lintegral_tsum (fun m => (measurable_const.indicator (shake_meas ..)).aemeasurable),
    ←l.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) l.summable]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [lintegral_indicator_const (shake_meas ..),←ofReal_measureReal,
    ←ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_left (shake_tail p q b e h g m) (Real.exp_pos _).le)
  rw [←Real.exp_nat_mul,mul_left_comm,←Real.exp_add,mul_assoc,←Real.exp_add]
  apply le_of_eq; congr 2; ring
#print axioms load_bound
end Corner.Bands

