/-
Staircase unimodality, the product saddle (paper: Lemma `lem:saddle`, Section 8).

Coins are 0-indexed: coin `k` (`0 ≤ k < 2n`) is the paper's step `k + 1`, with
`p_k = 1/(1 + e^{s c_k})` and `c_k = (k + 1) - h`, `h = n + 1/2`, as in `ProductLaw.p`.
The product saddle is `M_n(s) = n² - 𝔼_s W = n² - ∑_k (k+1) p_k` (`mean_W` identifies the sum with the
expectation of `W` under the product law `ProductLaw.weight`).

(a) `M_n` is differentiable with `M_n'(s) = ∑_k c_k² p_k(1 - p_k) > 0` (`n ≥ 1`), and `M_n(0) = -n/2`.
(b) For `s ≥ 0`, `M_n(s) + n/2 ≤ s n³/6`.
(c) `M_n(s) = -n/2 + ∑_{k<n} d_k tanh(s d_k/2)` with `d_k = h - (k+1)`, and `M_n(4/n) > N/2 = n(n-1)/4`
    for `n ≥ 15`.
-/
import Mathlib
import LeanProofs.Staircase.ProductLaw

namespace Staircase.Saddle

open Finset Real

/-- `c_k = (k + 1) - h`, `h = n + 1/2`. -/
noncomputable def c (n k : ℕ) : ℝ := (k : ℝ) + 1 - ((n : ℝ) + 1 / 2)

/-- Coin probabilities, indexed by `ℕ`; on `Fin (2n)` they are `ProductLaw.p` (`q_fin`). -/
noncomputable def q (n : ℕ) (s : ℝ) (k : ℕ) : ℝ := 1 / (1 + exp (s * c n k))

lemma q_fin (n : ℕ) (s : ℝ) (k : Fin (2 * n)) : ProductLaw.p n s k = q n s k := rfl

/-- The product saddle `M_n(s) = n² - ∑_k (k+1) p_k`. -/
noncomputable def M (n : ℕ) (s : ℝ) : ℝ := (n : ℝ) ^ 2 - ∑ k ∈ range (2 * n), ((k : ℝ) + 1) * q n s k

lemma q_pos (n : ℕ) (s : ℝ) (k : ℕ) : 0 < q n s k := by unfold q; positivity

lemma q_lt_one (n : ℕ) (s : ℝ) (k : ℕ) : q n s k < 1 := by
  unfold q
  rw [div_lt_one (by positivity)]
  linarith [exp_pos (s * c n k)]

lemma one_sub_q (n : ℕ) (s : ℝ) (k : ℕ) : 1 - q n s k = exp (s * c n k) / (1 + exp (s * c n k)) := by
  unfold q
  have : (0 : ℝ) < 1 + exp (s * c n k) := by positivity
  field_simp; ring

/-- Reversal: `c_{2n-1-k} = -c_k`. -/
lemma c_rev (n k : ℕ) (hk : k < 2 * n) : c n (2 * n - 1 - k) = -c n k := by
  unfold c
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

/-- `p_k + p_{2n+1-k} = 1` in the paper's indexing. -/
lemma q_rev (n : ℕ) (s : ℝ) (k : ℕ) (hk : k < 2 * n) : q n s (2 * n - 1 - k) = 1 - q n s k := by
  rw [one_sub_q]
  unfold q
  rw [c_rev n k hk, mul_neg, exp_neg]
  have : (0 : ℝ) < exp (s * c n k) := exp_pos _
  field_simp
  ring

/-- Reflection of a sum over `range (2n)`. -/
lemma sum_rev (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (2 * n), f (2 * n - 1 - k) = ∑ k ∈ range (2 * n), f k :=
  sum_range_reflect f (2 * n)

lemma sum_q (n : ℕ) (s : ℝ) : ∑ k ∈ range (2 * n), q n s k = n := by
  have h := sum_rev n (q n s)
  rw [sum_congr rfl fun k hk => q_rev n s k (mem_range.1 hk), sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul] at h
  push_cast at h
  linarith

/-- `∑_k c_k w_k = 0` for weights symmetric under reversal. -/
lemma sum_c_sym (n : ℕ) (w : ℕ → ℝ) (hw : ∀ k < 2 * n, w (2 * n - 1 - k) = w k) :
    ∑ k ∈ range (2 * n), c n k * w k = 0 := by
  have h := sum_rev n (fun k => c n k * w k)
  rw [sum_congr rfl fun k hk => by rw [c_rev n k (mem_range.1 hk), hw k (mem_range.1 hk)]] at h
  simp only [neg_mul, sum_neg_distrib] at h
  linarith

lemma w_sym (n : ℕ) (s : ℝ) (k : ℕ) (hk : k < 2 * n) :
    q n s (2 * n - 1 - k) * (1 - q n s (2 * n - 1 - k)) = q n s k * (1 - q n s k) := by
  rw [q_rev n s k hk]; ring

/-- `d p_k / d s = -c_k p_k (1 - p_k)`. -/
lemma hasDerivAt_q (n : ℕ) (s : ℝ) (k : ℕ) :
    HasDerivAt (fun t => q n t k) (-(c n k * q n s k * (1 - q n s k))) s := by
  have h1 : HasDerivAt (fun t => 1 + exp (t * c n k)) (exp (s * c n k) * c n k) s := by
    have := ((hasDerivAt_id s).mul_const (c n k)).exp
    simpa using this.const_add 1
  have hne : 1 + exp (s * c n k) ≠ 0 := by positivity
  have h2 := (h1.inv hne)
  have e : (fun t => q n t k) = fun t => (1 + exp (t * c n k))⁻¹ := by
    funext t; unfold q; rw [one_div]
  rw [e]
  convert h2 using 1
  rw [one_sub_q]; unfold q
  field_simp

lemma M_zero (n : ℕ) : M n 0 = -(n : ℝ) / 2 := by
  unfold M q
  simp only [zero_mul, exp_zero]
  have g : ∑ k ∈ range (2 * n), ((k : ℝ) + 1) = (2 * n) * (2 * n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        show 2 * m + 1 = 2 * m + 1 from rfl, ← sum_range_succ, show 2 * m + 1 = (2 * m).succ from rfl,
        sum_range_succ, ih]
      push_cast; ring
  rw [← sum_mul, g]
  ring

/-- **(a)** The derivative of the product saddle. -/
theorem hasDerivAt_M (n : ℕ) (s : ℝ) :
    HasDerivAt (M n) (∑ k ∈ range (2 * n), c n k ^ 2 * (q n s k * (1 - q n s k))) s := by
  have hd : HasDerivAt (M n) (-∑ k ∈ range (2 * n), ((k : ℝ) + 1) * -(c n k * q n s k * (1 - q n s k))) s := by
    unfold M
    apply HasDerivAt.const_sub
    exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_q n s k).const_mul _
  convert hd using 1
  -- (k+1) = c_k + h, and ∑ c_k w_k = 0
  have hz := sum_c_sym n (fun k => q n s k * (1 - q n s k)) (fun k hk => w_sym n s k hk)
  have : ∀ k : ℕ, -(((k : ℝ) + 1) * -(c n k * q n s k * (1 - q n s k))) =
      c n k ^ 2 * (q n s k * (1 - q n s k)) + ((n : ℝ) + 1 / 2) * (c n k * (q n s k * (1 - q n s k))) := by
    intro k; unfold c; ring
  rw [← sum_neg_distrib, sum_congr rfl fun k _ => this k, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]

/-- **(a)** `M_n' > 0` for `n ≥ 1`. -/
theorem deriv_pos (n : ℕ) (hn : 1 ≤ n) (s : ℝ) :
    0 < ∑ k ∈ range (2 * n), c n k ^ 2 * (q n s k * (1 - q n s k)) := by
  apply sum_pos
  · intro k _
    have hc : c n k ≠ 0 := by
      unfold c; intro h
      have : (2 : ℝ) * k + 1 = 2 * n := by linarith
      have : (2 * k + 1 : ℤ) = 2 * n := by exact_mod_cast this
      omega
    have := q_pos n s k; have := q_lt_one n s k
    have : 0 < c n k ^ 2 := by positivity
    have : 0 < q n s k * (1 - q n s k) := by nlinarith
    positivity
  · exact ⟨0, by simp; omega⟩

/-- **(a)** `M_n` is continuously differentiable: its derivative is continuous. -/
theorem continuous_deriv_M (n : ℕ) :
    Continuous (fun s => ∑ k ∈ range (2 * n), c n k ^ 2 * (q n s k * (1 - q n s k))) := by
  have hq : ∀ k, Continuous (fun s => q n s k) := fun k => by
    unfold q
    exact continuous_const.div (continuous_const.add ((continuous_id.mul continuous_const).rexp))
      (fun s => by positivity)
  exact continuous_finset_sum _ fun k _ => continuous_const.mul ((hq k).mul (continuous_const.sub (hq k)))

theorem deriv_M (n : ℕ) : deriv (M n) = fun s => ∑ k ∈ range (2 * n), c n k ^ 2 * (q n s k * (1 - q n s k)) := by
  funext s; exact (hasDerivAt_M n s).deriv

lemma strictMono_M (n : ℕ) (hn : 1 ≤ n) : StrictMono (M n) :=
  strictMono_of_hasDerivAt_pos (fun s => hasDerivAt_M n s) (fun s => deriv_pos n hn s)

/-- `∑_{k < N} (k + a)²` in closed form. -/
lemma sum_sq_shift (N : ℕ) (a : ℝ) :
    ∑ k ∈ range N, ((k : ℝ) + a) ^ 2 = N * a ^ 2 + a * N * (N - 1) + (N - 1) * N * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_c_sq (n : ℕ) : ∑ k ∈ range (2 * n), c n k ^ 2 = n * (4 * n ^ 2 - 1) / 6 := by
  unfold c
  rw [sum_congr rfl fun (k : ℕ) _ => show ((k : ℝ) + 1 - ((n : ℝ) + 1 / 2)) ^ 2 = ((k : ℝ) + (1 / 2 - n)) ^ 2 by ring,
    sum_sq_shift]
  push_cast; ring

/-- **(b)** For `s ≥ 0`, `M_n(s) + n/2 ≤ s n³/6`. -/
theorem M_upper (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : M n s + n / 2 ≤ s * n ^ 3 / 6 := by
  set K : ℝ := n * (4 * n ^ 2 - 1) / 24
  have hK : K ≤ (n : ℝ) ^ 3 / 6 := by
    have : (0 : ℝ) ≤ n := by positivity
    simp only [K]; nlinarith
  -- g(t) = K t - M t is monotone: g' = K - M' ≥ 0 since p(1-p) ≤ 1/4
  have hg : ∀ t, HasDerivAt (fun t => K * t - M n t)
      (K - ∑ k ∈ range (2 * n), c n k ^ 2 * (q n t k * (1 - q n t k))) t := fun t =>
    ((hasDerivAt_id t).const_mul K).sub (hasDerivAt_M n t) |>.congr_deriv (by simp)
  have hle : ∀ t, ∑ k ∈ range (2 * n), c n k ^ 2 * (q n t k * (1 - q n t k)) ≤ K := by
    intro t
    calc ∑ k ∈ range (2 * n), c n k ^ 2 * (q n t k * (1 - q n t k))
        ≤ ∑ k ∈ range (2 * n), c n k ^ 2 * (1 / 4) := by
          apply sum_le_sum; intro k _
          have : q n t k * (1 - q n t k) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * q n t k - 1)]
          exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = K := by rw [← sum_mul, sum_c_sq]; simp only [K]; ring
  have mono : Monotone (fun t => K * t - M n t) :=
    monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt)
      (fun t => by rw [(hg t).deriv]; linarith [hle t])
  have := mono hs
  simp only [mul_zero, zero_sub, M_zero] at this
  nlinarith

/-- `2 p_k - 1 = tanh(s d_k / 2)`, `d_k = -c_k`. -/
lemma two_q_sub_one (n : ℕ) (s : ℝ) (k : ℕ) : 2 * q n s k - 1 = tanh (s * (-c n k) / 2) := by
  rw [tanh_eq]
  unfold q
  set y := exp (s * c n k / 2) with hy
  have hy0 : 0 < y := exp_pos _
  have e1 : exp (s * c n k) = y ^ 2 := by rw [hy, sq, ← exp_add]; ring_nf
  have e2 : exp (s * -c n k / 2) = y⁻¹ := by rw [hy, ← exp_neg]; ring_nf
  have e3 : exp (-(s * -c n k / 2)) = y := by rw [hy]; ring_nf
  rw [e1, e2, e3]
  field_simp
  ring

/-- **(c)** `M_n(s) = -n/2 + ∑_{k<n} d_k tanh(s d_k / 2)`, `d_k = h - (k+1)`. -/
theorem M_tanh (n : ℕ) (s : ℝ) :
    M n s = -(n : ℝ) / 2 + ∑ k ∈ range n, (-c n k) * tanh (s * (-c n k) / 2) := by
  -- M = -n/2 - ∑_{k<2n} c_k p_k
  have h1 : M n s = -(n : ℝ) / 2 - ∑ k ∈ range (2 * n), c n k * q n s k := by
    unfold M
    have : ∀ k : ℕ, ((k : ℝ) + 1) * q n s k = c n k * q n s k + ((n : ℝ) + 1 / 2) * q n s k := by
      intro k; unfold c; ring
    rw [sum_congr rfl fun k _ => this k, sum_add_distrib, ← mul_sum, sum_q]
    ring
  -- split range (2n) into the first and the reflected second half
  have h2 : ∑ k ∈ range (2 * n), c n k * q n s k =
      ∑ k ∈ range n, (c n k * q n s k + (-c n k) * (1 - q n s k)) := by
    rw [two_mul, sum_range_add, sum_add_distrib]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    have e : n + (n - 1 - k) = 2 * n - 1 - k := by omega
    rw [e, c_rev n k (by omega), q_rev n s k (by omega)]
  rw [h1, h2]
  have : ∀ k : ℕ, c n k * q n s k + (-c n k) * (1 - q n s k) = -((-c n k) * tanh (s * (-c n k) / 2)) := by
    intro k; rw [← two_q_sub_one]; ring
  rw [sum_congr rfl fun k _ => this k, sum_neg_distrib]
  ring

lemma exp_two_gt_seven : (7 : ℝ) < exp 2 := by
  have h := exp_one_gt_d9
  have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  rw [this]; nlinarith

/-- `∑_{k<r} (a - k) = r a - r(r-1)/2`. -/
lemma sum_lin (r : ℕ) (a : ℝ) : ∑ k ∈ range r, (a - k) = r * a - r * (r - 1) / 2 := by
  induction r with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **(c)** `M_n(4/n) > N/2` for `n ≥ 15`, where `N = n(n-1)/2`. -/
theorem M_four_div_n (n : ℕ) (hn : 15 ≤ n) : (n : ℝ) * (n - 1) / 4 < M n (4 / n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn15 : (15 : ℝ) ≤ n := by exact_mod_cast hn
  set s : ℝ := 4 / n with hs
  have hs0 : 0 < s := by positivity
  -- the terms d_k (2 p_k - 1) of the tanh form, written via p_k
  have hform : M n s = -(n : ℝ) / 2 + ∑ k ∈ range n, (-c n k) * (2 * q n s k - 1) := by
    rw [M_tanh]; congr 1; refine sum_congr rfl fun k _ => ?_; rw [two_q_sub_one]
  have hd : ∀ k < n, 0 < -c n k := by
    intro k hk; unfold c
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith
  -- 2 p_k - 1 ≥ 0 when d_k > 0
  have hq_half : ∀ k < n, 0 ≤ 2 * q n s k - 1 := by
    intro k hk
    have hx : s * c n k ≤ 0 := by nlinarith [hd k hk]
    have he : exp (s * c n k) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 hx
    unfold q
    rw [show 2 * (1 / (1 + exp (s * c n k))) - 1 = (1 - exp (s * c n k)) / (1 + exp (s * c n k)) by
      field_simp; ring]
    exact div_nonneg (by linarith) (by positivity)
  -- for k < r = ⌊n/2⌋: s d_k ≥ 2, so 2 p_k - 1 ≥ 3/4
  set r := n / 2 with hr
  have hr_le : (r : ℝ) ≤ n / 2 := by
    have : 2 * r ≤ n := Nat.mul_div_le n 2
    have : (2 : ℝ) * r ≤ n := by exact_mod_cast this
    linarith
  have hr_ge : ((n : ℝ) - 1) / 2 ≤ r := by
    have : n ≤ 2 * r + 1 := by omega
    have : (n : ℝ) ≤ 2 * r + 1 := by exact_mod_cast this
    linarith
  have hbig : ∀ k < r, (3 : ℝ) / 4 ≤ 2 * q n s k - 1 := by
    intro k hk
    have hkr : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
    have hsd : 2 ≤ s * (-c n k) := by
      unfold c; rw [hs]
      rw [show 4 / (n : ℝ) * -((k : ℝ) + 1 - ((n : ℝ) + 1 / 2)) = 4 * ((n : ℝ) + 1 / 2 - (k + 1)) / n by ring,
        le_div_iff₀ hn0]
      linarith
    -- q = 1/(1 + e^{-s d}) ≥ 1/(1 + e^{-2}) ≥ 7/8
    have he : exp (s * c n k) ≤ exp (-2) := exp_le_exp.2 (by linarith)
    have he2 : exp (-2) < 1 / 7 := by
      rw [exp_neg, inv_lt_comm₀ (exp_pos 2) (by norm_num)]; norm_num; exact exp_two_gt_seven
    unfold q
    have hp : 0 < exp (s * c n k) := exp_pos _
    rw [show 2 * (1 / (1 + exp (s * c n k))) - 1 = (1 - exp (s * c n k)) / (1 + exp (s * c n k)) by
      field_simp; ring, le_div_iff₀ (by positivity)]
    linarith
  have hsub : ∑ k ∈ range r, (-c n k) * (3 / 4) ≤ ∑ k ∈ range n, (-c n k) * (2 * q n s k - 1) := by
    calc ∑ k ∈ range r, (-c n k) * (3 / 4)
        ≤ ∑ k ∈ range r, (-c n k) * (2 * q n s k - 1) := by
          apply sum_le_sum; intro k hk
          have hk := mem_range.1 hk
          exact mul_le_mul_of_nonneg_left (hbig k hk) (hd k (by omega)).le
      _ ≤ ∑ k ∈ range n, (-c n k) * (2 * q n s k - 1) := by
          apply sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          intro k hk _
          have hk := mem_range.1 hk
          exact mul_nonneg (hd k hk).le (hq_half k hk)
  have hlin : ∑ k ∈ range r, (-c n k) * (3 / 4) = 3 / 4 * (r * ((n : ℝ) - 1 / 2) - r * (r - 1) / 2) := by
    rw [← sum_mul, mul_comm]
    congr 1
    rw [← sum_lin]
    refine sum_congr rfl fun k _ => ?_
    unfold c; ring
  -- r n - r²/2 ≥ (n-1)(3n+1)/8 on (n-1)/2 ≤ r ≤ n/2
  have hf : ((n : ℝ) - 1) * (3 * n + 1) / 8 ≤ r * ((n : ℝ) - 1 / 2) - r * (r - 1) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr_ge) (sub_nonneg.2 hr_le)]
  rw [hform]
  nlinarith

/-- `M_n` is the mean of `n² - W` under the product law: `∑_U weight(U) = 1` and
`∑_U weight(U) W(U) = ∑_k (k+1) p_k`. -/
theorem sum_weight (n : ℕ) (s : ℝ) : ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U = 1 := by
  unfold ProductLaw.weight
  calc _ = ∏ k : Fin (2 * n), ∑ b : Bool, (if b then ProductLaw.p n s k else 1 - ProductLaw.p n s k) := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = 1 := prod_eq_one fun k _ => by simp [Fintype.univ_bool]

lemma mean_coord (n : ℕ) (s : ℝ) (j : Fin (2 * n)) :
    ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U * (if U j then ((j : ℝ) + 1) else 0) =
      ((j : ℝ) + 1) * q n s j := by
  have key : ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U * (if U j then ((j : ℝ) + 1) else 0) =
      ∏ k : Fin (2 * n), ∑ b : Bool, (if b then ProductLaw.p n s k else 1 - ProductLaw.p n s k) *
        (if k = j then (if b then ((j : ℝ) + 1) else 0) else 1) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun U _ => ?_
    unfold ProductLaw.weight
    rw [prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single j (fun k hk => by simp [hk])]
    simp
  rw [key, Fintype.prod_eq_single j (fun k hk => by simp [hk, Fintype.univ_bool])]
  simp [Fintype.univ_bool, q_fin]
  ring

theorem mean_W (n : ℕ) (s : ℝ) :
    ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U * (ProductLaw.W U : ℝ) =
      ∑ k ∈ range (2 * n), ((k : ℝ) + 1) * q n s k := by
  calc ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U * (ProductLaw.W U : ℝ)
      = ∑ U : Fin (2 * n) → Bool, ∑ j : Fin (2 * n),
          ProductLaw.weight n s U * (if U j then ((j : ℝ) + 1) else 0) := by
        refine sum_congr rfl fun U _ => ?_
        unfold ProductLaw.W
        push_cast
        rw [mul_sum]
    _ = ∑ j : Fin (2 * n), ∑ U : Fin (2 * n) → Bool,
          ProductLaw.weight n s U * (if U j then ((j : ℝ) + 1) else 0) := sum_comm
    _ = ∑ j : Fin (2 * n), ((j : ℝ) + 1) * q n s j := sum_congr rfl fun j _ => mean_coord n s j
    _ = ∑ k ∈ range (2 * n), ((k : ℝ) + 1) * q n s k :=
        Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) + 1) * q n s k) (2 * n)

end Staircase.Saddle
