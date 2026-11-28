import Mathlib
import LeanProofs.Staircase.QChain

/-!
# Lemma `lem:Q`(c): the jump probability of the chain `ℚ` (CF3b)

For `a > 0`, `A ≥ 0`, `L ≥ 1` and `v ≥ a√L`,
  `ℚ_v(|S_{2L} - v| > A√L) ≤ √(2 e^{-A²/4}) · √(2 + 4/a²)`.
Proof as in the paper: `ℚ_v(w) ≤ 4^{-L} (1 + |X|/(a√L))` with `X` the displacement, Cauchy-Schwarz, the second
moment `∑ X² = k 2^k`, and the Chernoff count `#{|X| > t} ≤ 2 · 2^k e^{-t²/(2k)}` from `∑ e^{λX} = (2 cosh λ)^k`.
The `L²` norm is bounded by `(1 + x)² ≤ 2 + 2x²`, giving `√(2 + 4/a²)`; with the `√2` from the tail this is the
paper's constant `√(4 + 8/a²) e^{-A²/8}`.
-/

open Finset Staircase.Reflection Staircase.QChain

namespace Staircase.QJump

/-- Displacement of a word. -/
def X (l : List Bool) : ℤ := endpt 0 l

lemma endpt_shift (v : ℤ) (l : List Bool) : endpt v l = v + X l := by
  unfold X
  induction l generalizing v with
  | nil => simp [endpt]
  | cons b l ih => simp only [endpt]; rw [ih (v + step b), ih (0 + step b)]; ring

lemma X_cons (b : Bool) (l : List Bool) : X (b :: l) = step b + X l := by
  unfold X; simp only [endpt]; rw [endpt_shift]; simp [X]

lemma card_words (k : ℕ) : (words k).card = 2 ^ k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have := sum_words_succ k (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at this
    rw [this, ih]; ring

lemma sum_X_sq (k : ℕ) : ∑ l ∈ words k, ((X l : ℝ)) ^ 2 = k * 2 ^ k := by
  induction k with
  | zero => simp [words, X, endpt]
  | succ k ih =>
    rw [sum_words_succ]
    simp only [X_cons, step, if_true, Bool.false_eq_true, if_false]
    push_cast
    have h1 : ∑ l ∈ words k, ((1 : ℝ) + X l) ^ 2 + ∑ l ∈ words k, ((-1 : ℝ) + X l) ^ 2 =
        ∑ l ∈ words k, (2 + 2 * (X l : ℝ) ^ 2) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun l _ => by ring
    rw [h1, sum_add_distrib, ← mul_sum, ih, sum_const, card_words, nsmul_eq_mul]
    push_cast; ring

lemma sum_exp (k : ℕ) (t : ℝ) : ∑ l ∈ words k, Real.exp (t * X l) = (2 * Real.cosh t) ^ k := by
  induction k with
  | zero => simp [words, X, endpt]
  | succ k ih =>
    rw [sum_words_succ]
    simp only [X_cons, step, if_true, Bool.false_eq_true, if_false]
    push_cast
    have : ∀ l, Real.exp (t * (1 + X l)) = Real.exp t * Real.exp (t * X l) := fun l => by
      rw [← Real.exp_add]; ring_nf
    have h' : ∀ l, Real.exp (t * (-1 + X l)) = Real.exp (-t) * Real.exp (t * X l) := fun l => by
      rw [← Real.exp_add]; ring_nf
    simp_rw [this, h', ← mul_sum, ih, Real.cosh_eq]
    ring

/-- Chernoff count for one tail. -/
lemma card_tail (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (((words k).filter (fun l => t < s * X l)).card : ℝ) ≤ 2 ^ k * Real.exp (-t ^ 2 / (2 * k)) := by
  set lam := t / k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : 0 ≤ lam := div_nonneg ht hk'.le
  have hmark : ∀ l ∈ words k, (if t < s * X l then (1 : ℝ) else 0) ≤ Real.exp (lam * (s * X l - t)) := by
    intro l _
    split_ifs with h
    · exact Real.one_le_exp (mul_nonneg hl (by linarith))
    · exact (Real.exp_pos _).le
  have hsum : ∑ l ∈ words k, Real.exp (lam * (s * X l - t)) = Real.exp (-lam * t) * (2 * Real.cosh lam) ^ k := by
    have : ∀ l, Real.exp (lam * (s * X l - t)) = Real.exp (-lam * t) * Real.exp ((lam * s) * X l) := fun l => by
      rw [← Real.exp_add]; ring_nf
    simp_rw [this, ← mul_sum, sum_exp]
    rcases hs with rfl | rfl
    · simp
    · simp [Real.cosh_neg]
  have hcosh : (2 * Real.cosh lam) ^ k ≤ 2 ^ k * Real.exp (k * lam ^ 2 / 2) := by
    rw [mul_pow]
    have := Real.cosh_le_exp_half_sq lam
    have h2 : Real.cosh lam ^ k ≤ Real.exp (lam ^ 2 / 2) ^ k :=
      pow_le_pow_left₀ (Real.cosh_pos _).le this k
    rw [← Real.exp_nat_mul] at h2
    have : (k : ℝ) * (lam ^ 2 / 2) = k * lam ^ 2 / 2 := by ring
    rw [this] at h2
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc (((words k).filter (fun l => t < s * X l)).card : ℝ)
      = ∑ l ∈ words k, (if t < s * X l then (1 : ℝ) else 0) := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
    _ ≤ ∑ l ∈ words k, Real.exp (lam * (s * X l - t)) := sum_le_sum hmark
    _ = Real.exp (-lam * t) * (2 * Real.cosh lam) ^ k := hsum
    _ ≤ Real.exp (-lam * t) * (2 ^ k * Real.exp (k * lam ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
    _ = 2 ^ k * Real.exp (-t ^ 2 / (2 * k)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        simp only [lam]
        field_simp
        ring

/-- Both tails: `#{|X| > t} ≤ 2 · 2^k e^{-t²/(2k)}`. -/
lemma card_abs_tail (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
    (((words k).filter (fun l => t < |(X l : ℝ)|)).card : ℝ) ≤ 2 * (2 ^ k * Real.exp (-t ^ 2 / (2 * k))) := by
  have hsub : (words k).filter (fun l => t < |(X l : ℝ)|) ⊆
      (words k).filter (fun l => t < 1 * (X l : ℝ)) ∪ (words k).filter (fun l => t < -1 * (X l : ℝ)) := by
    intro l hl
    simp only [mem_filter, mem_union] at hl ⊢
    rcases lt_abs.1 hl.2 with h | h
    · left; exact ⟨hl.1, by linarith⟩
    · right; exact ⟨hl.1, by linarith⟩
  have h1 := card_tail k hk t ht 1 (Or.inl rfl)
  have h2 := card_tail k hk t ht (-1) (Or.inr rfl)
  calc (((words k).filter (fun l => t < |(X l : ℝ)|)).card : ℝ)
      ≤ (((words k).filter (fun l => t < 1 * (X l : ℝ)) ∪
          (words k).filter (fun l => t < -1 * (X l : ℝ))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ (((words k).filter (fun l => t < 1 * (X l : ℝ))).card : ℝ) +
          (((words k).filter (fun l => t < -1 * (X l : ℝ))).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ _ := by linarith

/-- The weight bound `ℚ_v(w) ≤ 4^{-L}(1 + |X|/c)` for `0 < c ≤ v`. -/
lemma qw_le (v : ℤ) (c : ℝ) (hc : 0 < c) (hcv : c ≤ v) (l : List Bool) :
    qw v l ≤ (1 + |(X l : ℝ)| / c) / 2 ^ l.length := by
  unfold qw
  split_ifs with h
  · rw [endpt_shift]; push_cast
    have hv : (0 : ℝ) < v + 1 := by linarith
    have hp : (0 : ℝ) < 2 ^ l.length := by positivity
    have key : (v : ℝ) + X l + 1 ≤ (1 + |(X l : ℝ)| / c) * (v + 1) := by
      have h1 : (X l : ℝ) ≤ |(X l : ℝ)| := le_abs_self _
      have h2 : |(X l : ℝ)| ≤ |(X l : ℝ)| / c * (v + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith [abs_nonneg (X l : ℝ)]
      nlinarith
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith
  · positivity

/-- **Lemma `lem:Q`(c).** -/
theorem Q_jump (L : ℕ) (hL : 1 ≤ L) (a A : ℝ) (ha : 0 < a) (hA : 0 ≤ A) (v : ℤ)
    (hv : a * Real.sqrt L ≤ v) :
    ∑ l ∈ words (2 * L), (if A * Real.sqrt L < |((endpt v l - v : ℤ) : ℝ)| then qw v l else 0) ≤
      Real.sqrt (2 * Real.exp (-A ^ 2 / 4)) * Real.sqrt (2 + 4 / a ^ 2) := by
  set c := a * Real.sqrt L with hcdef
  have hsL : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  have hc : 0 < c := mul_pos ha hsL
  set t := A * Real.sqrt L
  have ht : 0 ≤ t := mul_nonneg hA hsL.le
  set N : ℝ := 2 ^ (2 * L)
  have hN : 0 < N := by positivity
  set E : List Bool → Prop := fun l => t < |(X l : ℝ)|
  -- step 1: weight bound
  have step1 : ∑ l ∈ words (2 * L), (if A * Real.sqrt L < |((endpt v l - v : ℤ) : ℝ)| then qw v l else 0) ≤
      (∑ l ∈ words (2 * L), (if E l then (1 : ℝ) else 0) * (1 + |(X l : ℝ)| / c)) / N := by
    rw [sum_div]
    refine sum_le_sum fun l hl => ?_
    have hlen := (mem_words _ _).1 hl
    rw [endpt_shift, show v + X l - v = X l by ring]
    simp only [E]
    split_ifs with h
    · rw [one_mul]; have := qw_le v c hc hv l; rwa [hlen] at this
    · simp
  -- step 2: Cauchy-Schwarz
  have step2 : (∑ l ∈ words (2 * L), (if E l then (1 : ℝ) else 0) * (1 + |(X l : ℝ)| / c)) ^ 2 ≤
      (∑ l ∈ words (2 * L), (if E l then (1 : ℝ) else 0) ^ 2) *
        ∑ l ∈ words (2 * L), (1 + |(X l : ℝ)| / c) ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  -- step 3: the two factors
  have hE : ∑ l ∈ words (2 * L), (if E l then (1 : ℝ) else 0) ^ 2 ≤ 2 * N * Real.exp (-A ^ 2 / 4) := by
    have : ∑ l ∈ words (2 * L), (if E l then (1 : ℝ) else 0) ^ 2 =
        (((words (2 * L)).filter E).card : ℝ) := by
      rw [← sum_boole]; refine sum_congr rfl fun l _ => by split_ifs <;> simp
    rw [this]
    have h := card_abs_tail (2 * L) (by omega) t ht
    have he : -t ^ 2 / (2 * ((2 * L : ℕ) : ℝ)) = -A ^ 2 / 4 := by
      simp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast
      field_simp; ring
    rw [he] at h
    linarith
  have hM : ∑ l ∈ words (2 * L), (1 + |(X l : ℝ)| / c) ^ 2 ≤ N * (2 + 4 / a ^ 2) := by
    have hpt : ∀ l, (1 + |(X l : ℝ)| / c) ^ 2 ≤ 2 + 2 * (X l : ℝ) ^ 2 / c ^ 2 := by
      intro l
      have : (|(X l : ℝ)| / c) ^ 2 = (X l : ℝ) ^ 2 / c ^ 2 := by rw [div_pow, sq_abs]
      rw [mul_div_assoc, ← this]
      nlinarith [sq_nonneg (1 - |(X l : ℝ)| / c)]
    refine (sum_le_sum fun l _ => hpt l).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_words, nsmul_eq_mul, ← sum_div, ← mul_sum, sum_X_sq]
    simp only [c, N]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
    ring
  -- step 4: combine
  set S := ∑ l ∈ words (2 * L), (if E l then (1 : ℝ) else 0) * (1 + |(X l : ℝ)| / c)
  have hS0 : 0 ≤ S := sum_nonneg fun l _ => by split_ifs <;> positivity
  have hS2 : S ^ 2 ≤ (2 * N * Real.exp (-A ^ 2 / 4)) * (N * (2 + 4 / a ^ 2)) :=
    step2.trans (mul_le_mul hE hM (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hS : S / N ≤ Real.sqrt (2 * Real.exp (-A ^ 2 / 4)) * Real.sqrt (2 + 4 / a ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), div_le_iff₀ hN]
    have hX0 : 0 ≤ 2 * Real.exp (-A ^ 2 / 4) * (2 + 4 / a ^ 2) := by positivity
    have hrhs : 0 ≤ Real.sqrt (2 * Real.exp (-A ^ 2 / 4) * (2 + 4 / a ^ 2)) * N := by positivity
    rw [← pow_le_pow_iff_left₀ hS0 hrhs two_ne_zero, mul_pow, Real.sq_sqrt hX0]
    nlinarith [hS2]
  exact step1.trans hS

end Staircase.QJump
