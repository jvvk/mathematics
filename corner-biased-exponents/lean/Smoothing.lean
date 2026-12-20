import SmallBall
noncomputable section
namespace Corner.Bands
def smooth (a D : ℝ) (t : ℕ) :=
  1 + a/128*Real.log ((D+128*t)/D)
def major (a D : ℝ) (t : ℕ) (x : ℝ) := 2 * kernel (D+128*t) x / smooth a D t
variable {a D : ℝ}
lemma smooth_one (ha : 0 < a) (hd : 0 < D) (t : ℕ) : 1 ≤ smooth a D t := by
  have k := Real.log_nonneg ((le_div_iff₀ hd).mpr
    (show 1*D ≤ D+128*t by linarith [Nat.cast_nonneg (α:=ℝ) t]))
  unfold smooth; exact le_add_of_nonneg_right (by positivity)
lemma smooth_step (ha : 0 < a) (hd : 0 < D) (t : ℕ) :
    smooth a D (t+1) ≤ (1+a/(D+128*t))*smooth a D t := by
  let r : ℝ := D+128*t
  have p : 0 < r := by unfold r; positivity
  have l : 0 < (r+128)/r := by positivity
  have e : smooth a D (t+1) = smooth a D t + a/128*Real.log ((r+128)/r) := by
    unfold smooth
    rw [show D+128*↑(t+1) = r+128 by unfold r; push_cast; ring,
      show (r+128)/D = (r+128)/r * (r/D) by field_simp,Real.log_mul l.ne' (by positivity)]
    unfold r; ring
  rw [e,add_mul,one_mul]
  apply add_le_add le_rfl
  calc
    _ ≤ a/128*((r+128)/r-1) := by gcongr; exact Real.log_le_sub_one_of_pos l
    _ = a/r := by field_simp; ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (smooth_one ha hd _)
lemma major_step (ha : 0 < a) (hb : a ≤ 1) (hd : 128 ≤ D) (t : ℕ) (x : ℝ) :
    avg a (major a D t) x ≤ major a D (t+1) x := by
  have d : 0 < D := by linarith
  let r : ℝ := D+128*t
  have l : 128 ≤ r := by unfold r; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have r0 : 0 < r := by linarith
  have u : 0 < smooth a D t := lt_of_lt_of_le zero_lt_one (smooth_one ha d _)
  have v : 0 < smooth a D (t+1) := lt_of_lt_of_le zero_lt_one (smooth_one ha d _)
  have y : 0 ≤ kernel (r+128) x := by unfold kernel; positivity
  have e : avg a (major a D t) x = 2 * avg a (kernel r) x / smooth a D t := by
    unfold avg major r; ring
  rw [e,major,show D+128*↑(t+1) = r+128 by unfold r; push_cast; ring]
  have w : 0 < 1+a/r := by positivity
  apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) y) v (smooth_step ha d t))
  change 2 * _ / _ ≤ _ / ((1+a/r)*_)
  rw [div_le_div_iff₀ u (mul_pos w u)]
  linear_combination 2*smooth a D t * rational_step l ha hb x
#print axioms major_step
end Corner.Bands

