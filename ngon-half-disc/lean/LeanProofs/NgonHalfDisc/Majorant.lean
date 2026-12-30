import LeanProofs.NgonHalfDisc.Chord
import LeanProofs.NgonHalfDisc.Mixed
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k}

lemma quintic_chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    π*x - 2*π*(0.823*x^3-0.30*x^5) ≤ sin (π*x) := by
  have h := trig7 (mul_nonneg pi_pos.le hx)
  have h₁ : π^2/12 ≤ 0.823 := by nlinarith [pi_lt_d6,pi_pos]
  have h₂ : 0.30 ≤ π^4/240 - π^6/10080 := by
    linarith [pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 4,pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 6]
  linarith [mul_le_mul_of_nonneg_right h₁ (mul_nonneg pi_pos.le (pow_nonneg hx 3)),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg pi_pos.le (pow_nonneg hx 5)),
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hu (by norm_num : 5 ≤ 7))
      (pow_nonneg pi_pos.le 7)]

lemma shift_quintic (hy : y ∈ simplex k) :
    R y-1 ≤ 0.823*(R y-1)^3 + 0.823*R y^3*S 3 y - 0.30*R y^5*(S 3 y)^2 := by
  have hr := R_ge y
  have hr0 := zero_le_one.trans hr
  have hs := sub_nonneg.mpr hr
  have H := (R_spec hy)
  have hm := (largest_iff hy hr0).mpr H.1.2
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    quintic_chord (mul_nonneg hr0 (X_nonneg hy i)) (by
      have hh := hm i
      rw [mul_assoc] at hh
      exact (le_of_mul_le_mul_left hh pi_pos).trans (by linarith))
  simp_rw [mul_pow (R y)] at h
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,X_sum,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at h
  have h₁ := sin_ge_sub_cube (mul_nonneg pi_pos.le hs)
  rw [show π*(R y-1) = π*R y-π by ring,sin_sub_pi] at h₁
  have h₂ := H.2.1
  simp_rw [radial,mul_assoc π (R y)] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (show π^2/12 ≤ 0.823 by nlinarith [pi_lt_d6,pi_pos])
    (mul_nonneg pi_pos.le (pow_nonneg hs 3))
  have h₄ := mul_le_mul_of_nonneg_left (S_power hy 2 2) (mul_nonneg pi_pos.le (pow_nonneg hr0 5))
  apply le_of_mul_le_mul_left _ pi_pos
  unfold S at *
  linarith

lemma shift_scalar {s x : ℝ} (hs : 0 ≤ s) (hu : s ≤ 0.38) (hx : 0 ≤ x)
    (h : s ≤ 0.823*s^3 + 0.823*(1+s)^3*x - 0.30*(1+s)^5*x^2) :
    s ≤ (0.823+2.3*s+3.2*s^2)*x := by
  let d := 1-0.823*s^2-0.075*(1+s)^5*s
  have hd : 0 < d := by
    unfold d
    linarith [pow_le_pow_left₀ hs hu 2,mul_le_mul
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+s) (by linarith : 1+s ≤ 1.38) 5)
      hu hs (by norm_num)]
  have he : 0.823*(1+s)^3-0.30*(1+s)^5*s ≤ d*(0.823+2.3*s+3.2*s^2) := by
    have H (n : ℕ) : s^(n+1) ≤ 0.38*s^n := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hu (pow_nonneg hs n)
    unfold d
    linarith [H 1,H 2,H 3,H 4,H 5,H 6,H 7]
  apply le_of_mul_le_mul_left _ hd
  have h' := mul_le_mul_of_nonneg_right he hx
  unfold d at *
  linarith [mul_nonneg (by positivity : 0 ≤ (1+s)^5) (sq_nonneg (x-s/2))]

lemma shift_poly (hy : y ∈ simplex k) :
    R y-1 ≤ (0.823+2.3*(R y-1)+3.2*(R y-1)^2)*S 3 y := by
  apply shift_scalar (sub_nonneg.mpr (R_ge _)) (by linarith [tight_radial hy]) (S_nonneg hy _)
  rw [show 1+(R y-1) = R y by ring]
  exact shift_quintic hy

def ca (m : ℕ) : ℝ := m*0.823
def cb (m : ℕ) : ℝ := m*1.8929 + (m:ℝ)*(m-1)/2*0.823^2
def cc (m : ℕ) : ℝ :=
  let g : ℝ := 0.38/2.15908
  (1.38^m-1-ca m*g-cb m*g^2)/g^3

lemma coeff_step (m : ℕ) :
    ca (m+1) = ca m + 0.823 ∧
    cb (m+1) = cb m + 1.8929 + 0.823*ca m ∧
    cc (m+1) = 1.38*cc m + 32.37725277248 + 7.59132528*ca m + 2.15908*cb m := by
  unfold cc ca cb
  push_cast
  rw [pow_succ]
  constructor
  · ring
  constructor <;> ring

lemma coeff_pos (m : ℕ) : 0 ≤ ca m ∧ 0 ≤ cb m ∧ 0 ≤ cc m := by
  induction m with
  | zero => norm_num [ca,cb,cc]
  | succ m ih =>
    obtain ⟨a,b,c⟩ := coeff_step m
    rw [a,b,c]
    obtain ⟨ha,hb,hc⟩ := ih
    exact ⟨by positivity,by positivity,by positivity⟩

def major (m : ℕ) (x : ℝ) := 1+ca m*x+cb m*x^2+cc m*x^3
lemma major_mono (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    major m x ≤ major m y := by
  obtain ⟨a,b,c⟩ := coeff_pos m
  unfold major
  gcongr

lemma major_step (m : ℕ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hu : s ≤ 0.38)
    (h : s ≤ (0.823+2.3*s+3.2*s^2)*x) :
    major m x * (1+s) ≤ major (m+1) x := by
  obtain ⟨a,b,c⟩ := coeff_pos m
  have h₁ : s ≤ 2.15908*x := by
    apply h.trans; apply mul_le_mul_of_nonneg_right _ hx
    linarith [pow_le_pow_left₀ hs hu 2]
  have h₂ : s ≤ 0.823*x+7.59132528*x^2 := by
    have ht : s^2 ≤ 0.38*(2.15908*x) := by
      rw [sq]; exact mul_le_mul hu h₁ hs (by norm_num)
    linarith [mul_le_mul_of_nonneg_right ht hx,mul_le_mul_of_nonneg_right h₁ hx]
  have h₃ : s ≤ 0.823*x+1.8929*x^2+32.37725277248*x^3 := by
    linarith [mul_le_mul_of_nonneg_right h₂ hx,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs h₁ 2) hx]
  obtain ⟨ha,hb,hc⟩ := coeff_step m
  unfold major
  rw [ha,hb,hc]
  linarith [mul_le_mul_of_nonneg_left h₂ (mul_nonneg a hx),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg b (sq_nonneg x)),
    mul_le_mul_of_nonneg_left hu (mul_nonneg c (pow_nonneg hx 3))]

theorem power_major (hy : y ∈ simplex k) (m : ℕ) :
    R y ^ m ≤ major m (S 3 y) := by
  induction m with
  | zero => norm_num [major,ca,cb,cc]
  | succ m ih =>
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (zero_le_one.trans (R_ge _))).trans
    simpa only [show 1+(R y-1) = R y by ring] using
      major_step m (S_nonneg hy 3) (sub_nonneg.mpr (R_ge y))
        (by linarith [tight_radial hy]) (shift_poly hy)
end Ngon
