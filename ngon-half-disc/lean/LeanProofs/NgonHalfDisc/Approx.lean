import LeanProofs.NgonHalfDisc.Partitions
import Mathlib.Analysis.Calculus.DSlope
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Series
abbrev Fam := (k : ℕ) → Vec k → ℝ
def ps (j : ℕ) : Fam := fun _ => S (j+1)
def cn (a : ℝ) : Fam := fun _ _ => a
def sh : Fam := fun _ y => R y-1
def rr : Fam := fun _ => R

-- Polynomials in the power sums, expressed as linear combinations.
inductive Poly : Fam → Prop
  | const (a : ℝ) : Poly (cn a)
  | add {f g : Fam} : Poly f → Poly g → Poly (f+g)
  | times {f : Fam} (j : ℕ) : Poly f → Poly (ps j*f)

variable {f g : Fam} {d : ℕ}
lemma Poly.scale (h : Poly f) (a : ℝ) : Poly (f*cn a) := by
  induction h with
  | const b => exact Poly.const (b*a)
  | add _ _ ih jh => rw [add_mul]; exact ih.add jh
  | times j _ ih => rw [mul_assoc]; exact ih.times j

lemma Poly.mul (h : Poly f) (l : Poly g) : Poly (f*g) := by
  induction h with
  | const b => rw [mul_comm]; exact l.scale b
  | add _ _ ih jh => rw [add_mul]; exact ih.add jh
  | times j _ ih => rw [mul_assoc]; exact ih.times j

def Bound (d : ℕ) (f : Fam) := ∃ c : ℝ, 0 ≤ c ∧
  ∀ k, ∀ y ∈ simplex k, |f k y| ≤ c * Z y^d

lemma Bound.add (h : Bound d f) (l : Bound d g) : Bound d (f+g) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,l⟩ := l
  refine ⟨a+b,by positivity,fun k y hy => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h k y hy) (l k y hy))

lemma Bound.neg (h : Bound d f) : Bound d (-f) := by
  simpa [Bound] using h

lemma Bound.mul {j : ℕ} (h : Bound d f) (l : Bound j g) : Bound (d+j) (f*g) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,l⟩ := l
  refine ⟨a*b,by positivity,fun k y hy => ?_⟩
  have hz := (Z_range hy).1
  simp only [Pi.mul_apply,abs_mul,pow_add]
  rw [mul_mul_mul_comm a]
  exact mul_le_mul (h k y hy) (l k y hy) (abs_nonneg _) (by positivity)

lemma Bound.weaken {j : ℕ} (h : Bound d f) (hj : j ≤ d) : Bound j f := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,fun k y hy => (h k y hy).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (Z_range hy).1.le (Z_range hy).2 hj) ha)⟩

lemma ps_bound (j : ℕ) : Bound j (ps j) := by
  refine ⟨1,zero_le_one,fun k y hy => ?_⟩
  rw [ps,abs_of_nonneg (S_nonneg hy _),one_mul]
  calc
    _ ≤ ∑ i, Z y ^ j * X y i := Finset.sum_le_sum fun i _ => by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (X_nonneg hy i) (X_le y i) j)
        (X_nonneg hy i)
    _ = _ := by rw [← Finset.mul_sum,X_sum,mul_one]

lemma Poly.bound (h : Poly f) : Bound 0 f := by
  induction h with
  | const a => exact ⟨|a|,abs_nonneg _,fun k y hy => by simp [cn]⟩
  | add _ _ ih jh => exact ih.add jh
  | times j _ ih => exact ((ps_bound j).mul ih).weaken (Nat.zero_le _)

def Good (d : ℕ) (f : Fam) := ∃ p, Poly p ∧ Bound d (f-p)

lemma Poly.good (h : Poly f) (d : ℕ) : Good d f :=
  ⟨f,h,0,le_rfl,fun _ _ _ => by simp⟩

lemma ps_good (d j : ℕ) : Good d (ps j) := by
  have h := (Poly.const 1).times j
  change Poly (ps j*1) at h
  rw [mul_one] at h
  exact h.good d

lemma Bound.good (h : Bound d f) : Good d f := by
  refine ⟨0,Poly.const 0,?_⟩
  rwa [sub_zero]

lemma Good.add (h : Good d f) (l : Good d g) : Good d (f+g) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,l⟩ := l
  exact ⟨_,hp.add hq,by rw [add_sub_add_comm]; exact h.add l⟩

lemma Good.weaken {j : ℕ} (h : Good d f) (hj : j ≤ d) : Good j f := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,h.weaken hj⟩

lemma Good.bound (h : Good d f) : Bound 0 f := by
  obtain ⟨p,hp,h⟩ := h
  simpa using (h.weaken (Nat.zero_le _)).add hp.bound

lemma Good.mul (h : Good d f) (l : Good d g) : Good d (f*g) := by
  have hb := l.bound
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,l⟩ := l
  refine ⟨_,hp.mul hq,?_⟩
  rw [show f*g-p*q = (f-p)*g + (g-q)*p by ring]
  exact (h.mul hb).add (l.mul hp.bound)

lemma Good.pow (h : Good d f) (j : ℕ) : Good d (f^j) := by
  induction j with
  | zero => rw [pow_zero]; exact (Poly.const 1).good _
  | succ j ih => rw [pow_succ]; exact ih.mul h

lemma Good.gain (h : Good (d+1) f) (hs : Bound 1 f) (l : Good d g) :
    Good (d+1) (f*g) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,l⟩ := l
  refine ⟨_,hp.mul hq,?_⟩
  rw [show f*g-p*q = (f-p)*q + (g-q)*f by ring]
  exact (h.mul hq.bound).add (l.mul hs)

lemma Good.gain_both (hd : 1 ≤ d) (h : Good d f) (hs : Bound 1 f)
    (l : Good d g) (ls : Bound 1 g) : Good (d+1) (f*g) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,l⟩ := l
  have hb : Bound 1 p := by simpa using hs.add (h.weaken hd).neg
  refine ⟨_,hp.mul hq,?_⟩
  rw [show f*g-p*q = (f-p)*g + (g-q)*p by ring]
  exact (h.mul ls).add (l.mul hb)

lemma sh_small : Bound 1 sh := by
  refine ⟨3,by norm_num,fun k y hy => ?_⟩
  rw [sh,abs_of_nonneg (sub_nonneg.mpr (R_ge _)),pow_one]
  exact (shift_le hy).trans (mul_le_mul_of_nonneg_left ((S3_le hy).trans
    (pow_le_of_le_one (Z_range hy).1.le (Z_range hy).2 (by norm_num))) (by norm_num))

lemma rr_good (h : Good d sh) : Good d rr := by
  rw [show rr = cn 1 + sh by ext k y; simp [rr,cn,sh]]
  exact ((Poly.const 1).good _).add h

lemma slope_id (f : ℝ → ℝ) (x : ℝ) : f x = f 0 + x*dslope f 0 x := by
  simpa [smul_eq_mul] using (show f x = f 0 + (x-0) • dslope f 0 x by
    rw [sub_smul_dslope]; ring)

def Entire (f : ℝ → ℝ) := ∀ x, AnalyticAt ℝ f x
variable {u : ℝ → ℝ}

lemma Entire.slope (hu : Entire u) : Entire (dslope u 0) := fun x => (hu x).dslope _

lemma Entire.bdd (hu : Entire u) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ Icc (0:ℝ) 2, |u x| ≤ c := by
  have h : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).image h.abs |>.bddAbove
  exact ⟨|c|,abs_nonneg _, fun x hx => (hc ⟨x,hx,rfl⟩).trans (le_abs_self _)⟩

def onShift (u : ℝ → ℝ) : Fam := fun _ y => u (R y-1)
lemma compose_sh (hu : Entire u) (hs : Good d sh) : Good d (onShift u) := by
  induction d generalizing u with
  | zero =>
    obtain ⟨c,hc,h⟩ := hu.bdd
    apply Bound.good
    refine ⟨c,hc,fun k y hy => ?_⟩
    rw [pow_zero,mul_one]
    exact h _ ⟨sub_nonneg.mpr (R_ge y),by linarith [radial_bound hy (R_ge _) le_rfl]⟩
  | succ d ih =>
    have he : onShift u = cn (u 0) + sh*onShift (dslope u 0) := by
      ext k y; exact slope_id _ _
    rw [he]
    exact ((Poly.const _).good _).add (hs.gain sh_small
      (ih hu.slope (hs.weaken (Nat.le_succ _))))
end Ngon.Series
