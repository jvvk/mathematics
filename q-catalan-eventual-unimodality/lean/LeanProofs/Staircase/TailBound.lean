/-
Staircase unimodality, Lemma A (analytic part): the sub-Gaussian height tail of Dyck paths.
With D_n = #Dyck paths of semilength n and M the maximum height,
  #{M ≥ h} ≤ 18432 · D_n · exp(-h^2 / (8n))   for all n, h ≥ 1,
i.e. P(M ≥ h) ≤ C_A exp(-h^2/(8n)) with the explicit constant C_A = 18432.
Route (as in the paper): #{M ≥ h} = Σ_{k ≥ 1} T(kd), d = h + 1 (Reflection.tail_count); each second difference
T(x) = c_{x-1} - 2c_x + c_{x+1} is ≤ 2048 · C_n · exp(-x^2/(4n)); then a geometric sum.
-/
import LeanProofs.Staircase.Reflection
import LeanProofs.Staircase.Binomial

namespace Staircase.TailBound

open Finset Real Staircase.Reflection

/-- The second difference `T(x) = c_{x-1} - 2 c_x + c_{x+1}`, `c_j = C(2n, n + j)`. -/
noncomputable def Tm (n x : ℕ) : ℝ := (c n ((x : ℤ) - 1) : ℝ) - 2 * c n x + c n ((x : ℤ) + 1)

/-- `C_n = C(2n, n) / (n + 1)`. -/
noncomputable def Cn (n : ℕ) : ℝ := ((2 * n).choose n : ℝ) / (n + 1)

lemma u_exp_le (u : ℝ) (hu : 0 ≤ u) : u * exp (-u) ≤ 1 := by
  have h1 : u ≤ exp u := by linarith [add_one_le_exp u]
  calc u * exp (-u) ≤ exp u * exp (-u) := by gcongr
    _ = 1 := by rw [← exp_add]; simp

lemma sq_exp_le (y : ℝ) (hy : 0 ≤ y) : y ^ 2 * exp (-y) ≤ 2 := by
  have h1 : y ^ 2 / 2 ≤ exp y := by nlinarith [quadratic_le_exp_of_nonneg hy]
  calc y ^ 2 * exp (-y) ≤ (2 * exp y) * exp (-y) := by gcongr; linarith
    _ = 2 := by rw [mul_assoc, ← exp_add]; simp

lemma c_cast (n x : ℕ) (hx : x ≤ 2 * n) : (c n x : ℝ) = ((2 * n).choose (n + x) : ℝ) := by
  rw [c_nat]; push_cast; rfl

lemma c_pred (n x : ℕ) (hx : 1 ≤ x) : (c n ((x : ℤ) - 1) : ℝ) = ((2 * n).choose (n + x - 1) : ℝ) := by
  have : ((x : ℤ) - 1) = ((x - 1 : ℕ) : ℤ) := by omega
  rw [this, c_nat, show n + (x - 1) = n + x - 1 by omega]; push_cast; rfl

lemma c_succ' (n x : ℕ) : (c n ((x : ℤ) + 1) : ℝ) = ((2 * n).choose (n + x + 1) : ℝ) := by
  rw [show ((x : ℤ) + 1) = ((x + 1 : ℕ) : ℤ) by push_cast; ring, c_nat, ← add_assoc]; push_cast; rfl

lemma c_vanish_real (n : ℕ) (j : ℤ) (hj : (n : ℤ) < |j|) : (c n j : ℝ) = 0 := by
  rw [c_vanish n j hj]; simp

/-- Second-difference identity over ℝ, `1 ≤ x ≤ n - 1`. -/
lemma Tm_identity (n x : ℕ) (hx1 : 1 ≤ x) (hx : x + 1 ≤ n) :
    Tm n x * ((n + 1 : ℝ) ^ 2 - x ^ 2) = ((2 * n).choose (n + x) : ℝ) * (4 * x ^ 2 - 2 * n - 2) := by
  have h := Staircase.second_difference n x hx1 hx
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at h'
  unfold Tm
  rw [c_pred n x hx1, c_cast n x (by omega), c_succ' n x]
  exact h'

/-- (P2) For `1 ≤ x ≤ n`: `T(x) ≤ 4 x^2 C_n exp(-x^2/(2n))`. -/
lemma Tm_le_P2 (n x : ℕ) (hn : 1 ≤ n) (hx1 : 1 ≤ x) (hx : x ≤ n) :
    Tm n x ≤ 4 * x ^ 2 * Cn n * exp (-(x : ℝ) ^ 2 / (2 * n)) := by
  have hg := Staircase.choose_gauss n x hn hx
  have hN : (0 : ℝ) < n + 1 := by positivity
  rcases Nat.lt_or_ge x n with hlt | heq
  · -- 1 ≤ x ≤ n - 1
    have hD : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 - x ^ 2 := by
      have : (x : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      nlinarith
    have hid := Tm_identity n x hx1 (by omega)
    have hD0 : (0 : ℝ) < (n + 1 : ℝ) ^ 2 - x ^ 2 := by linarith
    have hT : Tm n x = ((2 * n).choose (n + x) : ℝ) * (4 * x ^ 2 - 2 * n - 2) / ((n + 1 : ℝ) ^ 2 - x ^ 2) := by
      rw [← hid]; field_simp
    rw [hT, div_le_iff₀ hD0]
    have hc0 : (0 : ℝ) ≤ ((2 * n).choose (n + x) : ℝ) := by positivity
    have hstep : ((2 * n).choose (n + x) : ℝ) * (4 * x ^ 2 - 2 * n - 2) ≤
        ((2 * n).choose (n + x) : ℝ) * (4 * x ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hc0; linarith
    have hstep2 : ((2 * n).choose (n + x) : ℝ) * (4 * x ^ 2) ≤
        (((2 * n).choose n : ℝ) * exp (-(x : ℝ) ^ 2 / (2 * n))) * (4 * x ^ 2) := by
      apply mul_le_mul_of_nonneg_right hg; positivity
    have hstep3 : (((2 * n).choose n : ℝ) * exp (-(x : ℝ) ^ 2 / (2 * n))) * (4 * x ^ 2) ≤
        4 * x ^ 2 * Cn n * exp (-(x : ℝ) ^ 2 / (2 * n)) * ((n + 1 : ℝ) ^ 2 - x ^ 2) := by
      unfold Cn
      have hE : 0 ≤ ((2 * n).choose n : ℝ) * exp (-(x : ℝ) ^ 2 / (2 * n)) * (4 * x ^ 2) := by positivity
      rw [show 4 * (x : ℝ) ^ 2 * (((2 * n).choose n : ℝ) / (n + 1)) * exp (-(x : ℝ) ^ 2 / (2 * n)) *
          ((n + 1 : ℝ) ^ 2 - x ^ 2) = ((2 * n).choose n : ℝ) * exp (-(x : ℝ) ^ 2 / (2 * n)) * (4 * x ^ 2) *
          (((n + 1 : ℝ) ^ 2 - x ^ 2) / (n + 1)) by field_simp]
      have : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ 2 - x ^ 2) / (n + 1) := by rw [le_div_iff₀ hN]; linarith
      nlinarith
    linarith
  · -- x = n: T(n) = 2n - 2
    have hxn : x = n := le_antisymm hx heq
    subst hxn
    have hT : Tm x x = 2 * x - 2 := by
      unfold Tm
      rw [c_pred x x hx1, c_cast x x (by omega), c_vanish_real x ((x : ℤ) + 1) (by
        rw [abs_of_nonneg (by positivity)]; omega)]
      rw [show x + x - 1 = 2 * x - 1 by omega, show x + x = 2 * x by omega, Nat.choose_self,
        Nat.choose_symm_of_eq_add (show 2 * x = (2 * x - 1) + 1 by omega), Nat.choose_one_right]
      push_cast [show 1 ≤ 2 * x by omega]; ring
    rw [hT]
    have hg' : (1 : ℝ) ≤ ((2 * x).choose x : ℝ) * exp (-(x : ℝ) ^ 2 / (2 * x)) := by
      have := hg; rw [show x + x = 2 * x by omega, Nat.choose_self] at this; exact_mod_cast this
    unfold Cn
    have hx0 : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    rw [show 4 * (x : ℝ) ^ 2 * (((2 * x).choose x : ℝ) / (x + 1)) * exp (-(x : ℝ) ^ 2 / (2 * x)) =
        4 * (x : ℝ) ^ 2 / (x + 1) * (((2 * x).choose x : ℝ) * exp (-(x : ℝ) ^ 2 / (2 * x))) by ring]
    have h4 : 2 * (x : ℝ) - 2 ≤ 4 * (x : ℝ) ^ 2 / (x + 1) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h5 : 0 ≤ 4 * (x : ℝ) ^ 2 / (x + 1) := by positivity
    nlinarith

/-- (P3) For `1 ≤ x`, `2x ≤ n`: `T(x) ≤ (16/3) (x^2/(n+1)) C_n exp(-x^2/(2n))`. -/
lemma Tm_le_P3 (n x : ℕ) (hn : 1 ≤ n) (hx1 : 1 ≤ x) (hx : 2 * x ≤ n) :
    Tm n x ≤ 16 / 3 * ((x : ℝ) ^ 2 / (n + 1)) * Cn n * exp (-(x : ℝ) ^ 2 / (2 * n)) := by
  have hg := Staircase.choose_gauss n x hn (by omega)
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hxr : 2 * (x : ℝ) ≤ n := by exact_mod_cast hx
  have hD : 3 / 4 * (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 - x ^ 2 := by nlinarith
  have hD0 : (0 : ℝ) < (n + 1 : ℝ) ^ 2 - x ^ 2 := by nlinarith
  have hid := Tm_identity n x hx1 (by omega)
  have hT : Tm n x = ((2 * n).choose (n + x) : ℝ) * (4 * x ^ 2 - 2 * n - 2) / ((n + 1 : ℝ) ^ 2 - x ^ 2) := by
    rw [← hid]; field_simp
  rw [hT, div_le_iff₀ hD0]
  have hc0 : (0 : ℝ) ≤ ((2 * n).choose (n + x) : ℝ) := by positivity
  have h1 : ((2 * n).choose (n + x) : ℝ) * (4 * x ^ 2 - 2 * n - 2) ≤
      (((2 * n).choose n : ℝ) * exp (-(x : ℝ) ^ 2 / (2 * n))) * (4 * x ^ 2) := by
    calc _ ≤ ((2 * n).choose (n + x) : ℝ) * (4 * x ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hc0; linarith
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right hg; positivity
  have hP : 0 ≤ ((2 * n).choose n : ℝ) * exp (-(x : ℝ) ^ 2 / (2 * n)) * (4 * x ^ 2) := by positivity
  unfold Cn
  rw [show 16 / 3 * ((x : ℝ) ^ 2 / (n + 1)) * (((2 * n).choose n : ℝ) / (n + 1)) *
      exp (-(x : ℝ) ^ 2 / (2 * n)) * ((n + 1 : ℝ) ^ 2 - x ^ 2) =
      ((2 * n).choose n : ℝ) * exp (-(x : ℝ) ^ 2 / (2 * n)) * (4 * x ^ 2) *
      (4 / 3 * (((n + 1 : ℝ) ^ 2 - x ^ 2) / (n + 1) ^ 2)) by field_simp; ring]
  have : (1 : ℝ) ≤ 4 / 3 * (((n + 1 : ℝ) ^ 2 - x ^ 2) / (n + 1) ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
  nlinarith

lemma poly_le_pow (n : ℕ) : (2 * n + 1) * (n + 1) ≤ 4 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num
    · rw [pow_succ]; nlinarith

lemma exp_quarter_lt_two : exp (1 / 4 : ℝ) < 2 := by
  by_contra h
  push Not at h
  have h4 : (2 : ℝ) ^ 4 ≤ exp (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
  rw [← exp_nat_mul] at h4
  norm_num at h4
  linarith [exp_one_lt_d9]

lemma Cn_nonneg (n : ℕ) : 0 ≤ Cn n := by unfold Cn; positivity

/-- The term `x = n + 1`: `T(n+1) = 1 ≤ 2048 C_n exp(-(n+1)^2/(4n))`. -/
lemma one_le_top (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ 2048 * Cn n * exp (-((n + 1 : ℕ) : ℝ) ^ 2 / (4 * n)) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : (4 : ℝ) ^ n / ((2 * n + 1) * (n + 1)) ≤ Cn n := by
    have h := Nat.four_pow_le_two_mul_add_one_mul_central_binom n
    have h' : (4 : ℝ) ^ n ≤ (2 * n + 1) * ((2 * n).choose n : ℝ) := by exact_mod_cast h
    unfold Cn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hE : exp (-(n : ℝ) / 4) * exp (-1) ≤ exp (-((n + 1 : ℕ) : ℝ) ^ 2 / (4 * n)) := by
    rw [← exp_add]; apply exp_le_exp.mpr
    push_cast
    rw [show -(n : ℝ) / 4 + -1 = -((n : ℝ) ^ 2 + 4 * n) / (4 * n) by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hq : exp ((n : ℝ) / 4) ≤ 2 ^ n := by
    rw [show (n : ℝ) / 4 = n * (1 / 4) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_nonneg _) exp_quarter_lt_two.le n
  have he1 : exp (-1 : ℝ) ≥ 1 / 3 := by
    rw [exp_neg, ge_iff_le, div_le_iff₀ (by norm_num), inv_mul_eq_div, le_div_iff₀ (exp_pos 1)]
    linarith [exp_one_lt_d9]
  have hp : ((2 * n + 1) * (n + 1) : ℝ) ≤ 4 * 2 ^ n := by exact_mod_cast poly_le_pow n
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  -- 2048 C_n e^{-n/4} e^{-1} ≥ 2048 · 4^n / ((2n+1)(n+1)) / 2^n / 3 ≥ 2048/12
  have hen : exp (-(n : ℝ) / 4) = 1 / exp ((n : ℝ) / 4) := by rw [neg_div, exp_neg, one_div]
  have hA : (1 : ℝ) / 2 ^ n ≤ exp (-(n : ℝ) / 4) := by
    rw [hen]; exact one_div_le_one_div_of_le (exp_pos _) hq
  have hB : (2 : ℝ) ^ n / (4 * 2 ^ n) ≤ Cn n * exp (-(n : ℝ) / 4) := by
    calc (2 : ℝ) ^ n / (4 * 2 ^ n) ≤ (4 : ℝ) ^ n / ((2 * n + 1) * (n + 1)) * (1 / 2 ^ n) := by
          rw [h4, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hp (le_of_lt (mul_pos hpos hpos))]
      _ ≤ _ := mul_le_mul hC hA (by positivity) (Cn_nonneg n)
  have h14 : (2 : ℝ) ^ n / (4 * 2 ^ n) = 1 / 4 := by field_simp
  rw [h14] at hB
  calc (1 : ℝ) ≤ 2048 * ((1 / 4) * (1 / 3)) := by norm_num
    _ ≤ 2048 * ((Cn n * exp (-(n : ℝ) / 4)) * exp (-1)) := by gcongr
    _ = 2048 * Cn n * (exp (-(n : ℝ) / 4) * exp (-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by linarith [Cn_nonneg n])

/-- **Per-term bound.** For `n, x ≥ 1`: `T(x) ≤ 2048 C_n exp(-x^2/(4n))`. -/
theorem term_bound (n x : ℕ) (hn : 1 ≤ n) (hx1 : 1 ≤ x) :
    Tm n x ≤ 2048 * Cn n * exp (-(x : ℝ) ^ 2 / (4 * n)) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set E := exp (-(x : ℝ) ^ 2 / (4 * n))
  have hEE : exp (-(x : ℝ) ^ 2 / (2 * n)) = E * E := by
    rw [← exp_add]; congr 1; field_simp; ring
  have hE0 : 0 ≤ E := exp_nonneg _
  have hC0 := Cn_nonneg n
  rcases Nat.lt_or_ge n x with hgt | hle
  · rcases Nat.lt_or_ge (n + 1) x with hgt2 | hle2
    · -- x ≥ n + 2: all three binomials vanish
      have : Tm n x = 0 := by
        unfold Tm
        rw [c_vanish_real n _ (by rw [abs_of_nonneg (by omega)]; omega),
          c_vanish_real n _ (by rw [abs_of_nonneg (by omega)]; omega),
          c_vanish_real n _ (by rw [abs_of_nonneg (by omega)]; omega)]
        ring
      rw [this]; positivity
    · -- x = n + 1
      have hx : x = n + 1 := by omega
      have : Tm n x = 1 := by
        unfold Tm
        rw [c_vanish_real n ((x : ℤ)) (by rw [abs_of_nonneg (by omega)]; omega),
          c_vanish_real n ((x : ℤ) + 1) (by rw [abs_of_nonneg (by omega)]; omega),
          show ((x : ℤ) - 1) = ((n : ℕ) : ℤ) by omega, c_cast n n (by omega), show n + n = 2 * n by ring,
          Nat.choose_self]
        simp
      have h1 := one_le_top n hn
      rw [← hx] at h1
      rw [this]; exact h1
  · rcases Nat.lt_or_ge n (2 * x) with hbig | hsmall
    · -- n < 2x ≤ 2n
      have hP := Tm_le_P2 n x hn hx1 hle
      rw [hEE] at hP
      have hxr : (n : ℝ) < 2 * x := by exact_mod_cast hbig
      have hxn : (x : ℝ) ≤ n := by exact_mod_cast hle
      have hEn : E ≤ exp (-((n : ℝ) / 16)) := by
        apply exp_le_exp.mpr
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; nlinarith
      have hq : 4 * (x : ℝ) ^ 2 * E ≤ 2048 := by
        have h2 := sq_exp_le ((n : ℝ) / 16) (by positivity)
        calc 4 * (x : ℝ) ^ 2 * E ≤ 4 * (n : ℝ) ^ 2 * exp (-((n : ℝ) / 16)) := by
              gcongr
          _ = 1024 * (((n : ℝ) / 16) ^ 2 * exp (-((n : ℝ) / 16))) := by ring
          _ ≤ 1024 * 2 := by gcongr
          _ = 2048 := by norm_num
      calc Tm n x ≤ 4 * x ^ 2 * Cn n * (E * E) := hP
        _ = (4 * x ^ 2 * E) * Cn n * E := by ring
        _ ≤ 2048 * Cn n * E := by gcongr
    · -- 2x ≤ n
      have hP := Tm_le_P3 n x hn hx1 hsmall
      rw [hEE] at hP
      have hu := u_exp_le ((x : ℝ) ^ 2 / (4 * n)) (by positivity)
      rw [show -((x : ℝ) ^ 2 / (4 * n)) = -(x : ℝ) ^ 2 / (4 * n) by ring] at hu
      have hq : 16 / 3 * ((x : ℝ) ^ 2 / (n + 1)) * E ≤ 2048 := by
        have h1 : (x : ℝ) ^ 2 / (n + 1) ≤ 4 * ((x : ℝ) ^ 2 / (4 * n)) := by
          rw [show 4 * ((x : ℝ) ^ 2 / (4 * n)) = (x : ℝ) ^ 2 / n by field_simp]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
        calc 16 / 3 * ((x : ℝ) ^ 2 / (n + 1)) * E ≤ 16 / 3 * (4 * ((x : ℝ) ^ 2 / (4 * n))) * E := by
              gcongr
          _ = 64 / 3 * ((x : ℝ) ^ 2 / (4 * n) * E) := by ring
          _ ≤ 64 / 3 * 1 := by gcongr
          _ ≤ 2048 := by norm_num
      calc Tm n x ≤ 16 / 3 * ((x : ℝ) ^ 2 / (n + 1)) * Cn n * (E * E) := hP
        _ = (16 / 3 * ((x : ℝ) ^ 2 / (n + 1)) * E) * Cn n * E := by ring
        _ ≤ 2048 * Cn n * E := by gcongr

/-- The Dyck count `C(2n,n) - C(2n,n+1)` equals `C_n = C(2n,n)/(n+1)`. -/
lemma dyck_eq_Cn (n : ℕ) (hn : 1 ≤ n) : (cnt 0 n (2 * n) 0 0 : ℝ) = Cn n := by
  have hd := dyck_count n n le_rfl
  have hd' : (cnt 0 n (2 * n) 0 0 : ℝ) = (c n 0 : ℝ) - c n 1 := by exact_mod_cast hd
  rw [hd', show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
    c_cast n 0 (by omega), c_cast n 1 (by omega)]
  have hr := Staircase.choose_succ_ratio n 0 (by omega)
  have hr' : ((2 * n).choose (n + 1) : ℝ) * (n + 1) = ((2 * n).choose n : ℝ) * n := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hr
    push_cast at this
    simpa using this
  unfold Cn
  rw [eq_div_iff (by positivity), add_zero]
  linarith

lemma geom_le_nine (K : ℕ) : ∑ k ∈ range K, exp (-(1 / 8 : ℝ)) ^ (k + 1) ≤ 9 := by
  set r := exp (-(1 / 8 : ℝ))
  have hr0 : 0 ≤ r := exp_nonneg _
  have hr1 : r ≤ 8 / 9 := by
    have h := add_one_le_exp (1 / 8 : ℝ)
    simp only [r, exp_neg]
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
  have hg := geom_sum_mul_neg r K
  have hS : ∑ k ∈ range K, r ^ k ≤ 9 := by
    have hpos : (0 : ℝ) < 1 - r := by linarith
    have : (∑ k ∈ range K, r ^ k) * (1 - r) ≤ 1 := by rw [hg]; linarith [pow_nonneg hr0 K]
    have h9 : (1 : ℝ) ≤ 9 * (1 - r) := by linarith
    nlinarith [sum_nonneg (fun k (_ : k ∈ range K) => pow_nonneg hr0 k)]
  calc ∑ k ∈ range K, r ^ (k + 1) = r * ∑ k ∈ range K, r ^ k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ 1 * ∑ k ∈ range K, r ^ k :=
        mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg (fun k _ => pow_nonneg hr0 k))
    _ ≤ 9 := by linarith

/-- **Lemma A (height tail).** For `n, h ≥ 1`, the number of Dyck paths of semilength `n` with maximum height
`≥ h` is at most `18432 · D_n · exp(-h^2/(8n))`, where `D_n` is the number of Dyck paths: in probability,
`P(M ≥ h) ≤ 18432 exp(-h^2/(8n))`. -/
theorem height_tail (n h : ℕ) (hn : 1 ≤ n) (hh : 1 ≤ h) :
    (cnt 0 n (2 * n) 0 0 : ℝ) - cnt 0 ((h : ℤ) - 1) (2 * n) 0 0 ≤
      18432 * cnt 0 n (2 * n) 0 0 * exp (-(h : ℝ) ^ 2 / (8 * n)) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD := dyck_eq_Cn n hn
  have hC0 := Cn_nonneg n
  have hdh : exp (-((h : ℝ) + 1) ^ 2 / (8 * n)) ≤ exp (-(h : ℝ) ^ 2 / (8 * n)) := by
    apply exp_le_exp.mpr; apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ h := by positivity
    nlinarith
  rcases lt_or_ge ((h : ℝ) + 1) (Real.sqrt n) with hsmall | hbig
  · -- d^2 < n: the bound is trivial
    have hd2 : ((h : ℝ) + 1) ^ 2 < n := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hcnt : (0 : ℝ) ≤ cnt 0 ((h : ℤ) - 1) (2 * n) 0 0 := by positivity
    have he : (1 : ℝ) / 18432 ≤ exp (-(h : ℝ) ^ 2 / (8 * n)) := by
      have h1 : -(1 / 8 : ℝ) ≤ -(h : ℝ) ^ 2 / (8 * n) := by
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; nlinarith
      have h2 := add_one_le_exp (-(1 / 8 : ℝ))
      have h3 := exp_le_exp.mpr h1
      linarith
    rw [hD] at *
    nlinarith
  · -- d^2 ≥ n
    have hd2 : (n : ℝ) ≤ ((h : ℝ) + 1) ^ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have ht := tail_count n n le_rfl (h : ℤ) (by exact_mod_cast hh) (2 * n) le_rfl
    have ht' : (cnt 0 n (2 * n) 0 0 : ℝ) - cnt 0 ((h : ℤ) - 1) (2 * n) 0 0 =
        ∑ k ∈ range (2 * n), Tm n ((k + 1) * (h + 1)) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) ht
      push_cast at this
      rw [this]
      refine sum_congr rfl fun k _ => ?_
      unfold Tm; push_cast; ring_nf
    rw [ht']
    set E := exp (-((h : ℝ) + 1) ^ 2 / (8 * n))
    have hterm : ∀ k ∈ range (2 * n), Tm n ((k + 1) * (h + 1)) ≤
        2048 * Cn n * (E * exp (-(1 / 8 : ℝ)) ^ (k + 1)) := by
      intro k _
      have hb := term_bound n ((k + 1) * (h + 1)) hn (by nlinarith)
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← exp_nat_mul, ← exp_add]
      apply exp_le_exp.mpr
      push_cast
      have hk : (0 : ℝ) ≤ k := by positivity
      rw [show -(((k : ℝ) + 1) * ((h : ℝ) + 1)) ^ 2 / (4 * n) =
          -(2 * ((k : ℝ) + 1) ^ 2 * ((h : ℝ) + 1) ^ 2) / (8 * n) by field_simp; ring,
        show -((h : ℝ) + 1) ^ 2 / (8 * n) + ((k : ℝ) + 1) * -(1 / 8) =
          -(((h : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) * n) / (8 * n) by field_simp; ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : ((k : ℝ) + 1) * n ≤ ((k : ℝ) + 1) * ((h : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hd2 (by positivity)
      have h2 : ((k : ℝ) + 2) * ((h : ℝ) + 1) ^ 2 ≤ 2 * ((k : ℝ) + 1) ^ 2 * ((h : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      linarith
    calc ∑ k ∈ range (2 * n), Tm n ((k + 1) * (h + 1))
        ≤ ∑ k ∈ range (2 * n), 2048 * Cn n * (E * exp (-(1 / 8 : ℝ)) ^ (k + 1)) := sum_le_sum hterm
      _ = 2048 * Cn n * E * ∑ k ∈ range (2 * n), exp (-(1 / 8 : ℝ)) ^ (k + 1) := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ ≤ 2048 * Cn n * E * 9 := by gcongr; exact geom_le_nine _
      _ ≤ 18432 * Cn n * exp (-(h : ℝ) ^ 2 / (8 * n)) := by nlinarith [exp_nonneg (-((h : ℝ) + 1) ^ 2 / (8 * n))]
      _ = _ := by rw [hD]

end Staircase.TailBound
