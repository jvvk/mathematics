import Mathlib

/-!
# Alignment game with both players choosing `k` locations: payoff, marginals, certificate

Gerum and Lidbetter, *Alignment Games*, arXiv:2509.04509, Section 5.2. Locations `Fin n` with
    weights `c i > 0`;
the Hider and the Searcher each choose a `k`-subset and the Searcher pays `c (S ∆ H)`.
-/

open Finset

namespace AlignmentKSet

variable {n : ℕ}

/-- The weighted symmetric difference `c (S ∆ H)`. -/
def cost (c : Fin n → ℝ) (S H : Finset (Fin n)) : ℝ := ∑ i ∈ symmDiff S H, c i

/-- Indicator of a set as a real vector. -/
def ind (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 1 else 0

/-- Payoff in terms of (possibly fractional) inclusion vectors: `∑ c_i (x_i + y_i - 2 x_i y_i)`. -/
def E (c x y : Fin n → ℝ) : ℝ := ∑ i, c i * (x i + y i - 2 * x i * y i)

/-- A mixed strategy on `k`-sets. -/
structure IsMixed (k : ℕ) (p : Finset (Fin n) → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ p S
  sum_one : ∑ S, p S = 1
  card : ∀ S, p S ≠ 0 → S.card = k

/-- Marginals of a mixed strategy. -/
def marg (p : Finset (Fin n) → ℝ) (i : Fin n) : ℝ := ∑ S, p S * ind S i

lemma sum_ind (S : Finset (Fin n)) : ∑ i, ind S i = S.card := by
  simp [ind, Finset.sum_ite_mem]

lemma cost_eq (c : Fin n → ℝ) (S H : Finset (Fin n)) : cost c S H = E c (ind S) (ind H) := by
  unfold cost E ind
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ symmDiff S H)]
  have h1 : (Finset.univ.filter fun i => i ∈ symmDiff S H) = symmDiff S H := by ext; simp
  rw [h1, ← add_zero (∑ i ∈ symmDiff S H, c i)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_symmDiff.mp hi with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  · symm; refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, not_or,
      not_and, not_not] at hi
    by_cases h : i ∈ S
    · simp [h, hi.1 h]; norm_num
    · have : i ∉ H := fun hH => h (hi.2 hH)
      simp [h, this]

lemma cost_comm (c : Fin n → ℝ) (S H : Finset (Fin n)) : cost c S H = cost c H S := by
  unfold cost; rw [symmDiff_comm]

lemma marg_nonneg {k : ℕ} {p : Finset (Fin n) → ℝ} (hp : IsMixed k p) (i : Fin n) : 0 ≤ marg p i :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hp.nonneg S) (by unfold ind; split_ifs <;> norm_num)

/-- Mixed Searcher strategy against a pure Hider set: only the marginals matter. -/
lemma mixed_vs_pure (c : Fin n → ℝ) {k : ℕ} {p : Finset (Fin n) → ℝ} (hp : IsMixed k p)
    (H : Finset (Fin n)) : ∑ S, p S * cost c S H = E c (marg p) (ind H) := by
  simp only [cost_eq]
  unfold E
  conv_lhs => enter [2, S]; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ S, p S * ind H i = ind H i := by rw [← Finset.sum_mul, hp.sum_one, one_mul]
  have e : ∀ S, p S * (c i * (ind S i + ind H i - 2 * ind S i * ind H i))
      = c i * (p S * ind S i) + c i * (p S * ind H i) - 2 * c i * ind H i * (p S * ind S i) :=
    fun S => by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  unfold marg; ring

/-- Mixed Hider strategy against a pure Searcher set. -/
lemma pure_vs_mixed (c : Fin n → ℝ) {k : ℕ} {q : Finset (Fin n) → ℝ} (hq : IsMixed k q)
    (S : Finset (Fin n)) : ∑ H, q H * cost c S H = E c (ind S) (marg q) := by
  have : ∀ H, cost c S H = cost c H S := fun H => cost_comm c S H
  simp only [this, mixed_vs_pure c hq S, E]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Certificate (complementary slackness).** With `a_i = c_i (1 - 2 x_i)` and `b_i = c_i (1 - 2
y_i)`:
if the Hider's `y` is `1` where `a > t` and `0` where `a < t`, and the Searcher's `x` is `0` where
`b > s` and
`1` where `b < s`, then `x` holds every Hider `k`-set to at most `E x y` and `y` forces every
Searcher `k`-set to
pay at least `E x y`. -/
theorem certificate (c x y : Fin n → ℝ) (k : ℕ) (t s : ℝ)
    (hx : ∑ i, x i = k) (hy : ∑ i, y i = k)
    (ha1 : ∀ i, t < c i * (1 - 2 * x i) → y i = 1) (ha0 : ∀ i, c i * (1 - 2 * x i) < t → y i = 0)
    (hb0 : ∀ i, s < c i * (1 - 2 * y i) → x i = 0) (hb1 : ∀ i, c i * (1 - 2 * y i) < s → x i = 1) :
    (∀ H : Finset (Fin n), H.card = k → E c x (ind H) ≤ E c x y) ∧
    (∀ S : Finset (Fin n), S.card = k → E c x y ≤ E c (ind S) y) := by
  have hind0 : ∀ (S : Finset (Fin n)) i, 0 ≤ ind S i := fun S i => by unfold ind; split_ifs <;>
      norm_num
  have hind1 : ∀ (S : Finset (Fin n)) i, ind S i ≤ 1 := fun S i => by unfold ind; split_ifs <;>
      norm_num
  constructor
  · intro H hH
    have key : E c x (ind H) - E c x y = ∑ i, (c i * (1 - 2 * x i) - t) * (ind H i - y i) := by
      have hs : ∑ i, (ind H i - y i) = 0 := by
        rw [Finset.sum_sub_distrib, sum_ind, hH, hy]; ring
      have : ∑ i, (c i * (1 - 2 * x i) - t) * (ind H i - y i)
          = ∑ i, c i * (1 - 2 * x i) * (ind H i - y i) - t * ∑ i, (ind H i - y i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hs, mul_zero, sub_zero, E, E, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have : ∑ i, (c i * (1 - 2 * x i) - t) * (ind H i - y i) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      rcases lt_trichotomy (c i * (1 - 2 * x i)) t with h | h | h
      · rw [ha0 i h]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hind0 H i])
      · rw [h, sub_self, zero_mul]
      · rw [ha1 i h]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hind1 H i])
    linarith
  · intro S hS
    have key : E c (ind S) y - E c x y = ∑ i, (c i * (1 - 2 * y i) - s) * (ind S i - x i) := by
      have hs : ∑ i, (ind S i - x i) = 0 := by
        rw [Finset.sum_sub_distrib, sum_ind, hS, hx]; ring
      have : ∑ i, (c i * (1 - 2 * y i) - s) * (ind S i - x i)
          = ∑ i, c i * (1 - 2 * y i) * (ind S i - x i) - s * ∑ i, (ind S i - x i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hs, mul_zero, sub_zero, E, E, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have : 0 ≤ ∑ i, (c i * (1 - 2 * y i) - s) * (ind S i - x i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      rcases lt_trichotomy (c i * (1 - 2 * y i)) s with h | h | h
      · rw [hb1 i h]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hind1 S i])
      · rw [h, sub_self, zero_mul]
      · rw [hb0 i h]; exact mul_nonneg (by linarith) (by linarith [hind0 S i])
    linarith

end AlignmentKSet
