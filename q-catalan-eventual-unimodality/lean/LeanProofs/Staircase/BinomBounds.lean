/-
Staircase unimodality, Section 2 of route10_proof.md: two elementary binomial bounds.
Write p_m(d) = 2^{-m} C(m, (m+d)/2) when d is attainable (|d| ≤ m and m + d even), and 0 otherwise.
 (2.1) For m ≥ 1, p_m(d) ≤ √(2/m) for every d.
 (2.2) For D ≥ 0, m ≥ 16(D+2)², and attainable d with |d| ≤ D√m, p_m(d) ≥ (1/4) e^{-D²} / √m.
 (ratio) For attainable 0 ≤ u ≤ v of the same parity, p_m(v)/p_m(u) ≤ exp(-(v² - u²)/(2(m+1))).
Route for (2.2): instead of the paper's Chebyshev step we use the Wallis-type lower bound
C(2s,s)/4^s ≥ 1/(2√s), which gives p_m(d₀) ≥ 1/(2√m) at the central attainable point d₀ ∈ {0,1};
then the ratio p_m(u+2)/p_m(u) = (1-z)/(1+z) ≥ e^{-4z}, z = (u+1)/(m+1) ≤ 1/2, is multiplied along
the progression d₀, d₀+2, …, d. The upper ratio uses (1-z)/(1+z) ≤ e^{-2z}, 0 ≤ z < 1.
-/
import Mathlib

open Real

namespace Staircase.BinomBounds

/-- `d` is an attainable endpoint of an `m`-step ±1 walk. -/
def Attainable (m : ℕ) (d : ℤ) : Prop := |d| ≤ m ∧ Even ((m : ℤ) + d)

open Classical in
/-- `p_m(d) = 2^{-m} C(m, (m+d)/2)` for attainable `d`, and `0` otherwise. -/
noncomputable def p (m : ℕ) (d : ℤ) : ℝ :=
  if Attainable m d then ((m.choose (((m : ℤ) + d) / 2).toNat : ℕ) : ℝ) / 2 ^ m else 0

lemma p_two_mul_sub {m k : ℕ} (hk : k ≤ m) :
    p m (2 * (k : ℤ) - m) = (m.choose k : ℝ) / 2 ^ m := by
  have hA : Attainable m (2 * (k : ℤ) - m) := by
    refine ⟨?_, ⟨k, by ring⟩⟩
    rw [abs_le]; constructor <;> omega
  have hk' : (((m : ℤ) + (2 * (k : ℤ) - m)) / 2).toNat = k := by omega
  simp only [p, hA, ite_true, hk']

lemma exists_of_attainable {m : ℕ} {d : ℤ} (h : Attainable m d) :
    ∃ k : ℕ, k ≤ m ∧ d = 2 * (k : ℤ) - m := by
  obtain ⟨hd, r, hr⟩ := h
  rw [abs_le] at hd
  refine ⟨r.toNat, by omega, by omega⟩

/-! ### Central binomial probabilities `c s = C(2s,s)/4^s` -/

/-- `c s = C(2s, s) / 4^s`, the central probability of a `2s`-step walk. -/
noncomputable def c (s : ℕ) : ℝ := (Nat.centralBinom s : ℝ) / 4 ^ s

lemma c_nonneg (s : ℕ) : 0 ≤ c s := by unfold c; positivity

lemma c_succ (s : ℕ) : c (s + 1) = c s * ((2 * s + 1) / (2 * s + 2)) := by
  have h := Nat.succ_mul_centralBinom_succ s
  have h' : ((s : ℝ) + 1) * (Nat.centralBinom (s + 1) : ℝ) =
      2 * (2 * s + 1) * (Nat.centralBinom s : ℝ) := by exact_mod_cast h
  have hs : (0 : ℝ) < s + 1 := by positivity
  have hcb : (Nat.centralBinom (s + 1) : ℝ) = 2 * (2 * s + 1) * Nat.centralBinom s / (s + 1) := by
    rw [eq_div_iff hs.ne']; linarith
  unfold c
  rw [hcb, pow_succ]
  field_simp
  ring

/-- `c(s)² ≤ 1/(s+1)`, by induction from `(2s+1)²(s+2) ≤ 4(s+1)³`. -/
lemma c_sq_le (s : ℕ) : c s ^ 2 ≤ 1 / (s + 1) := by
  induction s with
  | zero => simp [c]
  | succ s ih =>
    rw [c_succ, mul_pow]
    have hq : 0 ≤ ((2 * (s : ℝ) + 1) / (2 * s + 2)) ^ 2 := by positivity
    calc c s ^ 2 * ((2 * (s : ℝ) + 1) / (2 * s + 2)) ^ 2
        ≤ 1 / (s + 1) * ((2 * (s : ℝ) + 1) / (2 * s + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right ih hq
      _ ≤ 1 / (((s + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          rw [div_pow, div_mul_div_comm, one_mul,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (s : ℝ)]

/-- `c(s)² ≥ 1/(4s)` for `s ≥ 1`, by induction from `(2s+1)² ≥ 4s(s+1)`. -/
lemma c_sq_ge {s : ℕ} (hs : 1 ≤ s) : 1 / (4 * s) ≤ c s ^ 2 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num [c, Nat.centralBinom, Nat.choose]
  | succ s hs ih =>
    rw [c_succ, mul_pow]
    have hq : 0 ≤ ((2 * (s : ℝ) + 1) / (2 * s + 2)) ^ 2 := by positivity
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    calc 1 / (4 * (((s + 1 : ℕ)) : ℝ))
        ≤ 1 / (4 * s) * ((2 * (s : ℝ) + 1) / (2 * s + 2)) ^ 2 := by
          push_cast
          rw [div_pow, div_mul_div_comm, one_mul,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (s : ℝ)]
      _ ≤ c s ^ 2 * ((2 * (s : ℝ) + 1) / (2 * s + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right ih hq

/-! ### The modal value `C(m, ⌊m/2⌋)/2^m` -/

/-- The modal probability `C(m, ⌊m/2⌋)/2^m` is `c s` for `m = 2s` and `c (s+1)` for `m = 2s+1`. -/
lemma mode_even (s : ℕ) : ((2 * s).choose (2 * s / 2) : ℝ) / 2 ^ (2 * s) = c s := by
  have h1 : 2 * s / 2 = s := by omega
  rw [h1, c, Nat.centralBinom_eq_two_mul_choose, pow_mul]
  norm_num

lemma mode_odd (s : ℕ) : ((2 * s + 1).choose ((2 * s + 1) / 2) : ℝ) / 2 ^ (2 * s + 1) = c (s + 1) := by
  have h1 : (2 * s + 1) / 2 = s := by omega
  have h2 : Nat.centralBinom (s + 1) = 2 * (2 * s + 1).choose s := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (s + 1) = 2 * s + 1 + 1 by ring,
      Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  rw [h1, c, h2, show (4 : ℝ) ^ (s + 1) = 2 * 2 ^ (2 * s + 1) by
    rw [pow_succ, pow_succ, pow_mul]; norm_num; ring]
  push_cast
  field_simp

/-- Upper bound on the mode: `C(m, ⌊m/2⌋)/2^m ≤ √(2/m)` for `m ≥ 1`. -/
lemma mode_le {m : ℕ} (hm : 1 ≤ m) : (m.choose (m / 2) : ℝ) / 2 ^ m ≤ √(2 / m) := by
  obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [mode_even]
    have hs : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    refine (c_sq_le s).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [mode_odd]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    refine (c_sq_le (s + 1)).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Lower bound on the mode: `C(m, ⌊m/2⌋)/2^m ≥ 1/(2√m)` for `m ≥ 1`. -/
lemma mode_ge {m : ℕ} (hm : 1 ≤ m) : 1 / (2 * √m) ≤ (m.choose (m / 2) : ℝ) / 2 ^ m := by
  have hsq : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hpos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  -- reduce to `1 ≤ 4 m x²` with `x ≥ 0`
  suffices H : ∀ x : ℝ, 0 ≤ x → 1 ≤ 4 * m * x ^ 2 → 1 / (2 * √m) ≤ x by
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [mode_even]
      refine H _ (c_nonneg s) ?_
      have h := c_sq_ge (show 1 ≤ s by omega)
      have hs : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      rw [div_le_iff₀ (by positivity)] at h
      push_cast
      nlinarith
    · rw [mode_odd]
      refine H _ (c_nonneg (s + 1)) ?_
      have h := c_sq_ge (show 1 ≤ s + 1 by omega)
      rw [div_le_iff₀ (by positivity)] at h
      push_cast at h ⊢
      nlinarith [c_nonneg (s + 1), sq_nonneg (c (s + 1))]
  intro x hx h
  have hy0 : 0 ≤ x * (2 * √(m : ℝ)) := by positivity
  have hy2 : (x * (2 * √(m : ℝ))) ^ 2 = 4 * m * x ^ 2 := by
    calc (x * (2 * √(m : ℝ))) ^ 2 = 4 * √(m : ℝ) ^ 2 * x ^ 2 := by ring
      _ = 4 * m * x ^ 2 := by rw [hsq]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hy0, hy2]

/-- **(2.1)** For `m ≥ 1`, every `p_m(d) ≤ √(2/m)`. -/
theorem p_le_sqrt {m : ℕ} (hm : 1 ≤ m) (d : ℤ) : p m d ≤ √(2 / m) := by
  by_cases hA : Attainable m d
  · obtain ⟨k, hk, rfl⟩ := exists_of_attainable hA
    rw [p_two_mul_sub hk]
    refine le_trans ?_ (mode_le hm)
    gcongr
    exact_mod_cast Nat.choose_le_middle k m
  · simp only [p, hA, ite_false]
    positivity

/-! ### Ratio steps -/

/-- Lower step: with `u = 2j - m ≥ 0` and `z = (u+1)/(m+1) ≤ 1/2`,
`C(m, j+1) ≥ C(m, j) e^{-4z}`. -/
lemma step_lower {m j : ℕ} (hj : j < m) (hu : (m : ℝ) ≤ 2 * j)
    (hz : 2 * (2 * (j : ℝ) - m + 1) ≤ m + 1) :
    (m.choose j : ℝ) * Real.exp (-(4 * (2 * (j : ℝ) - m + 1) / (m + 1))) ≤ m.choose (j + 1) := by
  have hrec := Nat.choose_succ_right_eq m j
  have hrec' : (m.choose (j + 1) : ℝ) * (j + 1) = m.choose j * ((m : ℝ) - j) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hrec
    push_cast [Nat.cast_sub hj.le] at this
    linarith
  set z : ℝ := (2 * (j : ℝ) - m + 1) / (m + 1) with hzdef
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hz0 : 0 ≤ z := by rw [hzdef]; apply div_nonneg <;> linarith
  have hz2 : z ≤ 1 / 2 := by rw [hzdef, div_le_iff₀ hm1]; linarith
  have hjz : (j : ℝ) + 1 = (m + 1) * (1 + z) / 2 := by rw [hzdef]; field_simp; ring
  have hmz : (m : ℝ) - j = (m + 1) * (1 - z) / 2 := by rw [hzdef]; field_simp; ring
  have hexp : -(4 * (2 * (j : ℝ) - m + 1) / (m + 1)) = -(4 * z) := by rw [hzdef]; ring
  rw [hexp]
  have he : (1 + 4 * z) * Real.exp (-(4 * z)) ≤ 1 := by
    have h1 := Real.add_one_le_exp (4 * z)
    have h2 : Real.exp (4 * z) * Real.exp (-(4 * z)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(4 * z))]
  -- (j+1) e^{-4z} ≤ (m - j)
  have key : ((j : ℝ) + 1) * Real.exp (-(4 * z)) ≤ (m : ℝ) - j := by
    rw [hjz, hmz]
    have hpoly : (1 + z) ≤ (1 - z) * (1 + 4 * z) := by nlinarith
    have hE := Real.exp_pos (-(4 * z))
    have : (1 + z) * Real.exp (-(4 * z)) ≤ (1 - z) := by
      calc (1 + z) * Real.exp (-(4 * z)) ≤ (1 - z) * (1 + 4 * z) * Real.exp (-(4 * z)) :=
            mul_le_mul_of_nonneg_right hpoly hE.le
        _ = (1 - z) * ((1 + 4 * z) * Real.exp (-(4 * z))) := by ring
        _ ≤ (1 - z) * 1 := mul_le_mul_of_nonneg_left he (by linarith)
        _ = 1 - z := mul_one _
    nlinarith
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have hC : (0 : ℝ) ≤ m.choose j := by positivity
  have : (m.choose j : ℝ) * Real.exp (-(4 * z)) * (j + 1) ≤ m.choose (j + 1) * (j + 1) := by
    rw [hrec']
    nlinarith [mul_le_mul_of_nonneg_left key hC]
  exact le_of_mul_le_mul_right this hj1

/-- `(1-z)/(1+z) ≤ e^{-2z}` in the form `(1-z) ≤ (1+z) e^{-2z}`, for `0 ≤ z < 1`. -/
lemma one_sub_le_one_add_mul_exp {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    1 - z ≤ (1 + z) * Real.exp (-(2 * z)) := by
  have habs : |z| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h0 : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * z ^ (2 * 0 + 1) ≤
      Real.log (1 + z) - Real.log (1 - z) :=
    le_hasSum hs 0 (fun k _ => by positivity)
  norm_num at h0
  -- 2z ≤ log((1+z)/(1-z)), so e^{2z} ≤ (1+z)/(1-z)
  have hp : 0 < 1 - z := by linarith
  have hq : 0 < 1 + z := by linarith
  have hlog : 2 * z ≤ Real.log ((1 + z) / (1 - z)) := by
    rw [Real.log_div hq.ne' hp.ne']; linarith
  have hexp : Real.exp (2 * z) ≤ (1 + z) / (1 - z) := by
    calc Real.exp (2 * z) ≤ Real.exp (Real.log ((1 + z) / (1 - z))) := Real.exp_le_exp.mpr hlog
      _ = (1 + z) / (1 - z) := Real.exp_log (div_pos hq hp)
  rw [le_div_iff₀ hp] at hexp
  have h2 : Real.exp (2 * z) * Real.exp (-(2 * z)) = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-(2 * z))
  nlinarith [mul_le_mul_of_nonneg_right hexp hE.le]

/-- Upper step: with `u = 2j - m ≥ 0` and `z = (u+1)/(m+1)`, `C(m, j+1) ≤ C(m, j) e^{-2z}`. -/
lemma step_upper {m j : ℕ} (hj : j < m) (hu : (m : ℝ) ≤ 2 * j) :
    (m.choose (j + 1) : ℝ) ≤ m.choose j * Real.exp (-(2 * (2 * (j : ℝ) - m + 1) / (m + 1))) := by
  have hrec := Nat.choose_succ_right_eq m j
  have hrec' : (m.choose (j + 1) : ℝ) * (j + 1) = m.choose j * ((m : ℝ) - j) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hrec
    push_cast [Nat.cast_sub hj.le] at this
    linarith
  set z : ℝ := (2 * (j : ℝ) - m + 1) / (m + 1) with hzdef
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hz0 : 0 ≤ z := by rw [hzdef]; apply div_nonneg <;> linarith
  have hz1 : z < 1 := by rw [hzdef, div_lt_iff₀ hm1]; linarith
  have hjz : (j : ℝ) + 1 = (m + 1) * (1 + z) / 2 := by rw [hzdef]; field_simp; ring
  have hmz : (m : ℝ) - j = (m + 1) * (1 - z) / 2 := by rw [hzdef]; field_simp; ring
  have hexp : -(2 * (2 * (j : ℝ) - m + 1) / (m + 1)) = -(2 * z) := by rw [hzdef]; ring
  rw [hexp]
  have key : (m : ℝ) - j ≤ ((j : ℝ) + 1) * Real.exp (-(2 * z)) := by
    rw [hjz, hmz]
    have := one_sub_le_one_add_mul_exp hz0 hz1
    nlinarith
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have hC : (0 : ℝ) ≤ m.choose j := by positivity
  have : (m.choose (j + 1) : ℝ) * (j + 1) ≤ m.choose j * Real.exp (-(2 * z)) * (j + 1) := by
    rw [hrec']
    nlinarith [mul_le_mul_of_nonneg_left key hC]
  exact le_of_mul_le_mul_right this hj1

/-- Product of lower steps along `j, j+1, …, j+n`. -/
lemma ratio_lower {m j : ℕ} (hu : (m : ℝ) ≤ 2 * j) (n : ℕ) (hn : j + n ≤ m)
    (hz : 2 * (2 * ((j + n : ℕ) : ℝ) - m - 1) ≤ m + 1) :
    (m.choose j : ℝ) * Real.exp (-(((2 * ((j + n : ℕ) : ℝ) - m) ^ 2 - (2 * (j : ℝ) - m) ^ 2) / (m + 1)))
      ≤ m.choose (j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hz ih ⊢
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have ih' := ih (by omega) (by linarith)
    have hj' : (m : ℝ) ≤ 2 * ((j + n : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hst := step_lower (m := m) (j := j + n) (by omega) hj' (by push_cast; linarith)
    push_cast at hst
    have hE := Real.exp_pos (-(4 * (2 * ((j : ℝ) + n) - m + 1) / (m + 1)))
    calc (m.choose j : ℝ) *
          Real.exp (-(((2 * ((j : ℝ) + (n + 1)) - m) ^ 2 - (2 * (j : ℝ) - m) ^ 2) / (m + 1)))
        = (m.choose j : ℝ) *
            Real.exp (-(((2 * ((j : ℝ) + n) - m) ^ 2 - (2 * (j : ℝ) - m) ^ 2) / (m + 1))) *
            Real.exp (-(4 * (2 * ((j : ℝ) + n) - m + 1) / (m + 1))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
      _ ≤ (m.choose (j + n) : ℝ) * Real.exp (-(4 * (2 * ((j : ℝ) + n) - m + 1) / (m + 1))) :=
          mul_le_mul_of_nonneg_right ih' hE.le
      _ ≤ m.choose (j + n + 1) := hst
      _ = m.choose (j + (n + 1)) := by rw [add_assoc]

/-- Product of upper steps along `j, j+1, …, j+n`. -/
lemma ratio_upper {m j : ℕ} (hu : (m : ℝ) ≤ 2 * j) (n : ℕ) (hn : j + n ≤ m) :
    (m.choose (j + n) : ℝ) ≤ m.choose j *
      Real.exp (-(((2 * ((j + n : ℕ) : ℝ) - m) ^ 2 - (2 * (j : ℝ) - m) ^ 2) / (2 * (m + 1)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have ih' := ih (by omega)
    have hj' : (m : ℝ) ≤ 2 * ((j + n : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hst := step_upper (m := m) (j := j + n) (by omega) hj'
    push_cast at hst
    have hE := Real.exp_pos (-(2 * (2 * ((j : ℝ) + n) - m + 1) / (m + 1)))
    calc (m.choose (j + (n + 1)) : ℝ) = m.choose (j + n + 1) := by rw [add_assoc]
      _ ≤ (m.choose (j + n) : ℝ) * Real.exp (-(2 * (2 * ((j : ℝ) + n) - m + 1) / (m + 1))) := hst
      _ ≤ (m.choose j : ℝ) *
            Real.exp (-(((2 * ((j : ℝ) + n) - m) ^ 2 - (2 * (j : ℝ) - m) ^ 2) / (2 * (m + 1)))) *
            Real.exp (-(2 * (2 * ((j : ℝ) + n) - m + 1) / (m + 1))) :=
          mul_le_mul_of_nonneg_right ih' hE.le
      _ = (m.choose j : ℝ) *
          Real.exp (-(((2 * ((j : ℝ) + (n + 1)) - m) ^ 2 - (2 * (j : ℝ) - m) ^ 2) / (2 * (m + 1)))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring

/-! ### Main statements in the paper's notation -/

lemma p_neg (m : ℕ) (d : ℤ) : p m (-d) = p m d := by
  by_cases hA : Attainable m d
  · obtain ⟨k, hk, rfl⟩ := exists_of_attainable hA
    rw [show -(2 * (k : ℤ) - m) = 2 * ((m - k : ℕ) : ℤ) - m by push_cast [hk]; ring,
      p_two_mul_sub (Nat.sub_le m k), p_two_mul_sub hk, Nat.choose_symm hk]
  · have hA' : ¬ Attainable m (-d) := by
      rintro ⟨h1, r, hr⟩
      exact hA ⟨by rwa [abs_neg] at h1, ⟨m - r, by omega⟩⟩
    simp only [p, hA, hA', ite_false]

/-- **Upper ratio bound.** For attainable `0 ≤ u ≤ v` (same parity as `m`),
`p_m(v) / p_m(u) ≤ exp(-(v² - u²)/(2(m+1)))`. -/
theorem p_ratio_le {m : ℕ} {u v : ℤ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hu : Attainable m u) (hv : Attainable m v) :
    p m v / p m u ≤ Real.exp (-(((v : ℝ) ^ 2 - (u : ℝ) ^ 2) / (2 * (m + 1)))) := by
  obtain ⟨j, hj, rfl⟩ := exists_of_attainable hu
  obtain ⟨k, hk, rfl⟩ := exists_of_attainable hv
  have hjk : j ≤ k := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [p_two_mul_sub hj, p_two_mul_sub hk]
  have hm2 : (m : ℝ) ≤ 2 * j := by exact_mod_cast (show m ≤ 2 * j by omega)
  have h := ratio_upper hm2 n hk
  have hCpos : (0 : ℝ) < m.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [div_div_div_cancel_right₀ (by positivity), div_le_iff₀ hCpos]
  push_cast at h ⊢
  linarith

/-- **(2.2)** For `D ≥ 0`, `m ≥ 16(D+2)²` and attainable `d` with `|d| ≤ D√m`,
`p_m(d) ≥ (1/4) e^{-D²} / √m`. -/
theorem p_ge {m : ℕ} {D : ℝ} {d : ℤ} (hD : 0 ≤ D) (hm : 16 * (D + 2) ^ 2 ≤ m)
    (hA : Attainable m d) (hd : |(d : ℝ)| ≤ D * √m) :
    (1 / 4) * Real.exp (-D ^ 2) / √m ≤ p m d := by
  -- reduce to `d ≥ 0`
  wlog hd0 : 0 ≤ d generalizing d
  · have h := this (d := -d) (by
        obtain ⟨h1, r, hr⟩ := hA
        exact ⟨by rwa [abs_neg], ⟨m - r, by omega⟩⟩) (by push_cast; rwa [abs_neg]) (by omega)
    rwa [p_neg] at h
  have hm64 : (64 : ℝ) ≤ m := by nlinarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hmR : (0 : ℝ) < m := by linarith
  have hsq : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hmR.le
  have hspos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hmR
  -- √m ≥ 4(D+2), hence D ≤ √m / 4
  have hs4 : 4 * (D + 2) ≤ √(m : ℝ) := by
    rw [show 4 * (D + 2) = √((4 * (D + 2)) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hdR : (d : ℝ) ≤ D * √m := by
    have := le_abs_self (d : ℝ); linarith
  have hdm4 : (d : ℝ) ≤ m / 4 := by nlinarith
  obtain ⟨k, hk, rfl⟩ := exists_of_attainable hA
  -- central index j₀ = m - ⌊m/2⌋ (so d₀ = 2 j₀ - m ∈ {0, 1})
  set j₀ := m - m / 2 with hj₀
  have hj₀k : j₀ ≤ k := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj₀k
  have hj₀m : (m : ℝ) ≤ 2 * j₀ := by exact_mod_cast (show m ≤ 2 * j₀ by omega)
  have hd₀1 : 2 * (j₀ : ℝ) - m ≤ 1 := by
    have : 2 * j₀ ≤ m + 1 := by omega
    have : (2 * (j₀ : ℝ)) ≤ m + 1 := by exact_mod_cast this
    linarith
  push_cast at hdm4 hdR hd ⊢
  have hzc : 2 * (2 * ((j₀ + n : ℕ) : ℝ) - m - 1) ≤ m + 1 := by push_cast; linarith
  have hlow := ratio_lower hj₀m n hk hzc
  push_cast at hlow
  -- exponent bound: (d² - d₀²)/(m+1) ≤ D²
  set dd : ℝ := 2 * ((j₀ : ℝ) + n) - m with hdd
  have hdd0 : 0 ≤ dd := by rw [hdd]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hexpo : (dd ^ 2 - (2 * (j₀ : ℝ) - m) ^ 2) / (m + 1) ≤ D ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : dd ^ 2 ≤ D ^ 2 * m := by
      have : dd ≤ D * √m := hdR
      nlinarith [mul_self_nonneg (D * √(m : ℝ)), sq_nonneg (2 * (j₀ : ℝ) - m)]
    nlinarith [sq_nonneg (2 * (j₀ : ℝ) - m), sq_nonneg D]
  have hexp_le : Real.exp (-D ^ 2) ≤ Real.exp (-((dd ^ 2 - (2 * (j₀ : ℝ) - m) ^ 2) / (m + 1))) :=
    Real.exp_le_exp.mpr (by linarith)
  -- central value: C(m, j₀) = C(m, ⌊m/2⌋) and its probability is ≥ 1/(2√m) ≥ 1/(4√m)
  have hcen : (m.choose j₀ : ℝ) / 2 ^ m ≥ 1 / (2 * √m) := by
    rw [hj₀, Nat.choose_symm (Nat.div_le_self m 2)]
    exact mode_ge hm1
  rw [show (2 * ((j₀ : ℤ) + n) - m) = 2 * ((j₀ + n : ℕ) : ℤ) - m by push_cast; ring,
    p_two_mul_sub hk]
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hE := Real.exp_pos (-D ^ 2)
  have hcen' : (1 / 4) / √m ≤ (m.choose j₀ : ℝ) / 2 ^ m := by
    refine le_trans ?_ hcen
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (1 / 4) * Real.exp (-D ^ 2) / √m = (1 / 4) / √m * Real.exp (-D ^ 2) := by ring
    _ ≤ (m.choose j₀ : ℝ) / 2 ^ m * Real.exp (-((dd ^ 2 - (2 * (j₀ : ℝ) - m) ^ 2) / (m + 1))) :=
        mul_le_mul hcen' hexp_le hE.le (by positivity)
    _ = (m.choose j₀ : ℝ) * Real.exp (-((dd ^ 2 - (2 * (j₀ : ℝ) - m) ^ 2) / (m + 1))) / 2 ^ m := by
        ring
    _ ≤ (m.choose (j₀ + n) : ℝ) / 2 ^ m := by
        gcongr

end Staircase.BinomBounds
