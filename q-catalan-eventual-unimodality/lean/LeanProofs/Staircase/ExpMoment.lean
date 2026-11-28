/-
Staircase unimodality, Lemma A (exponential moment). If a random variable M with values in {0, ..., N-1}
(law q) has the sub-Gaussian tail P(M ≥ k) ≤ C exp(-k^2/(8n)) for k ≥ 1, then for every t ≥ 0
  E exp(t M) ≤ (1 + C) exp(4 n t^2).
With M the maximum height of a uniform Dyck path (TailBound.height_tail, C = 18432) and J ≤ n M,
this gives E exp(σ J) ≤ (1 + C) exp(4 Σ^2), Σ = σ n^{3/2}.
Proof: t k ≤ 4 n t^2 + k^2/(16 n); then Abel summation against a_k = exp(k^2/(16n)) and the telescoping bound
(a_k - a_{k-1})/a_k^2 ≤ 1/a_{k-1} - 1/a_k.
-/
import Mathlib

namespace Staircase.ExpMoment

open Finset Real

/-- Abel summation: `Σ_{h<N} q_h a_h = a_0 Σ_{h<N} q_h + Σ_{1 ≤ k < N} (a_k - a_{k-1}) Σ_{k ≤ h < N} q_h`. -/
lemma abel (q a : ℕ → ℝ) (N : ℕ) :
    ∑ h ∈ range N, q h * a h = a 0 * ∑ h ∈ range N, q h +
      ∑ k ∈ Ico 1 N, (a k - a (k - 1)) * ∑ h ∈ Ico k N, q h := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp; ring
    · simp only [sum_range_succ]
      rw [ih, sum_Ico_succ_top (show 1 ≤ N by omega)]
      have e : ∑ k ∈ Ico 1 N, (a k - a (k - 1)) * ∑ h ∈ Ico k (N + 1), q h =
          ∑ k ∈ Ico 1 N, ((a k - a (k - 1)) * ∑ h ∈ Ico k N, q h + (a k - a (k - 1)) * q N) :=
        sum_congr rfl (fun k hk => by
          rw [sum_Ico_succ_top (show k ≤ N by simp at hk; omega)]; ring)
      have htel : ∑ k ∈ Ico 1 N, (a k - a (k - 1)) = a (N - 1) - a 0 := by
        rw [sum_Ico_eq_sum_range]
        have h2 : ∀ i ∈ range (N - 1), a (1 + i) - a (1 + i - 1) = a (i + 1) - a i := by
          intro i _; rw [show 1 + i - 1 = i by omega, add_comm]
        rw [sum_congr rfl h2, sum_range_sub (fun i => a i)]
      rw [e, sum_add_distrib, ← sum_mul, htel, Nat.Ico_succ_singleton, sum_singleton]
      ring

/-- Telescoping: for positive nondecreasing `a`, `Σ_{1 ≤ k < N} (a_k - a_{k-1}) / a_k^2 ≤ 1 / a_0`. -/
lemma tele (a : ℕ → ℝ) (hpos : ∀ k, 0 < a k) (hmono : Monotone a) (N : ℕ) :
    ∑ k ∈ Ico 1 N, (a k - a (k - 1)) / a k ^ 2 ≤ 1 / a 0 := by
  have hterm : ∀ k ∈ Ico 1 N, (a k - a (k - 1)) / a k ^ 2 ≤ 1 / a (k - 1) - 1 / a k := by
    intro k _
    have h1 := hpos k
    have h2 := hpos (k - 1)
    have hm : a (k - 1) ≤ a k := hmono (by omega)
    have e : 1 / a (k - 1) - 1 / a k = (a k - a (k - 1)) / (a (k - 1) * a k) := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  refine (sum_le_sum hterm).trans ?_
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N <;> simpa using (one_div_pos.mpr (hpos 0)).le
  · rw [sum_Ico_eq_sum_range]
    have h2 : ∀ i ∈ range (N - 1), 1 / a (1 + i - 1) - 1 / a (1 + i) =
        (fun i => 1 / a i) i - (fun i => 1 / a i) (i + 1) := by
      intro i _; simp only; rw [show 1 + i - 1 = i by omega, add_comm]
    rw [sum_congr rfl h2, sum_range_sub']
    linarith [one_div_pos.mpr (hpos (N - 1))]

/-- **Exponential moment from the sub-Gaussian tail.** -/
theorem exp_moment (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (q : ℕ → ℝ) (hq : ∀ h, 0 ≤ q h)
    (hsum : ∑ h ∈ range N, q h = 1) (C : ℝ) (hC : 0 ≤ C)
    (htail : ∀ k, 1 ≤ k → ∑ h ∈ Ico k N, q h ≤ C * exp (-(k : ℝ) ^ 2 / (8 * n)))
    (t : ℝ) (ht : 0 ≤ t) :
    ∑ h ∈ range N, q h * exp (t * h) ≤ (1 + C) * exp (4 * n * t ^ 2) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℕ → ℝ := fun k => exp ((k : ℝ) ^ 2 / (16 * n))
  have hapos : ∀ k, 0 < a k := fun k => exp_pos _
  have hamono : Monotone a := by
    intro i j hij; apply exp_le_exp.mpr; apply div_le_div_of_nonneg_right _ (by positivity)
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have ha0 : a 0 = 1 := by simp [a]
  have hsq : ∀ k : ℕ, exp (-(k : ℝ) ^ 2 / (8 * n)) = 1 / a k ^ 2 := by
    intro k; simp only [a]; rw [← exp_nat_mul, one_div, ← exp_neg]; congr 1; field_simp; ring
  -- step 1: AM-GM
  have hpt : ∀ h : ℕ, exp (t * h) ≤ exp (4 * n * t ^ 2) * a h := by
    intro h; simp only [a]; rw [← exp_add]; apply exp_le_exp.mpr
    rw [show 4 * (n : ℝ) * t ^ 2 + (h : ℝ) ^ 2 / (16 * n) = (64 * (n : ℝ) ^ 2 * t ^ 2 + (h : ℝ) ^ 2) / (16 * n) by
      field_simp; ring, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (8 * n * t - h)]
  have h1 : ∑ h ∈ range N, q h * exp (t * h) ≤ exp (4 * n * t ^ 2) * ∑ h ∈ range N, q h * a h := by
    rw [mul_sum]; refine sum_le_sum fun h _ => ?_
    calc q h * exp (t * h) ≤ q h * (exp (4 * n * t ^ 2) * a h) := by gcongr; exact hq h; exact hpt h
      _ = _ := by ring
  -- step 2: Abel + telescoping
  have h2 : ∑ h ∈ range N, q h * a h ≤ 1 + C := by
    rw [abel, hsum, ha0, one_mul]
    have hk : ∀ k ∈ Ico 1 N, (a k - a (k - 1)) * ∑ h ∈ Ico k N, q h ≤ C * ((a k - a (k - 1)) / a k ^ 2) := by
      intro k hk
      have hd : 0 ≤ a k - a (k - 1) := by linarith [hamono (show k - 1 ≤ k by omega)]
      calc (a k - a (k - 1)) * ∑ h ∈ Ico k N, q h ≤ (a k - a (k - 1)) * (C * (1 / a k ^ 2)) := by
            gcongr; rw [← hsq]; exact htail k (by simp at hk; omega)
        _ = _ := by ring
    have := tele a hapos hamono N
    rw [ha0] at this
    have h3 := sum_le_sum hk
    rw [← mul_sum] at h3
    nlinarith
  calc _ ≤ exp (4 * n * t ^ 2) * ∑ h ∈ range N, q h * a h := h1
    _ ≤ exp (4 * n * t ^ 2) * (1 + C) := by gcongr
    _ = _ := by ring

end Staircase.ExpMoment
