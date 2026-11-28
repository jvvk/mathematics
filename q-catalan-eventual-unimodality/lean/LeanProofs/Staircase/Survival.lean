/-
Staircase unimodality, survival of a walk with upward drift (paper: Lemma `lem:survival`(a), Section 8).

Steps are independent, step `i` is up with probability `p i`; words are lists (`Reflection.words K`) and
`wt p i l` is the probability of the word `l` when its first step has index `i`. `sv p i x K` is the probability
that the walk from `x` stays `≥ 0` for `K` steps (`QChain.nnB`).

* `hit_le`: if every `p k ≥ 1/(1+r)` with `0 < r ≤ 1`, the walk from `x ≥ 0` reaches `-1` within `K` steps with
  probability `≤ r^{x+1}`; so `sv ≥ 1 - r` (`sv_ge`). This is the finite form of the martingale `r^{S_k}`
  argument of the paper (optional stopping at `-1`), done by first-step induction, and it applies to
  inhomogeneous steps directly: with logits `≥ λ/2`, `r = e^{-λ/2}`.
* `sv_mono`: survival is monotone in the starting height; `sv_le_const`: if every `p k ≤ q` the survival
  probability is at most that of the homogeneous walk with up-probability `q` (the paper's coupling).
* `sv_le_abs`: for the homogeneous walk, `(K+2) P(S_k ≥ 0, k ≤ K) ≤ 2 (𝔼|S_K| + 1)`, from the ballot count
  `#{nonnegative walks to z} · ((K+z)/2 + 1) = #{walks to z} · (z + 1)` (`ballot`, by reflection);
* `abs_moment`: `𝔼|S_K| ≤ dK + √K`, `d = 2q - 1`, from `𝔼 S_K = dK` and `𝔼 S_K² = K + d²K(K-1)`;
* `survival_upper`: with `q = 1/(1 + e^{-a})`, `a ≥ 0`, `K ≥ 1`: `P(S_k ≥ 0, k ≤ K) ≤ a + 4/√K`.
-/
import Mathlib
import LeanProofs.Staircase.Reflection
import LeanProofs.Staircase.QChain
import LeanProofs.Staircase.QJump
import LeanProofs.Staircase.BridgeReflection

namespace Staircase.Survival

open Finset Staircase.Reflection Staircase.QChain

/-- Probability of the word `l` when its first step has index `i`. -/
noncomputable def wt (p : ℕ → ℝ) : ℕ → List Bool → ℝ
  | _, [] => 1
  | i, b :: l => (if b then p i else 1 - p i) * wt p (i + 1) l

lemma words_disj (K : ℕ) :
    Disjoint ((words K).map ⟨List.cons true, List.cons_injective⟩)
      ((words K).map ⟨List.cons false, List.cons_injective⟩) := by
  rw [disjoint_left]
  intro l h1 h2
  simp only [mem_map, Function.Embedding.coeFn_mk] at h1 h2
  obtain ⟨a, _, rfl⟩ := h1
  obtain ⟨b, _, hb⟩ := h2
  simp at hb

/-- First-step decomposition of a sum over words. -/
lemma sum_words_succ (K : ℕ) (g : List Bool → ℝ) :
    ∑ l ∈ words (K + 1), g l = ∑ l ∈ words K, (g (true :: l) + g (false :: l)) := by
  rw [words, sum_union (words_disj K), sum_map, sum_map, ← sum_add_distrib]
  rfl

lemma sum_wt (p : ℕ → ℝ) (K : ℕ) : ∀ i, ∑ l ∈ words K, wt p i l = 1 := by
  induction K with
  | zero => intro i; simp [words, wt]
  | succ K ih =>
    intro i
    rw [sum_words_succ]
    simp only [wt, ite_true, Bool.false_eq_true, ite_false]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih]
    ring

lemma wt_nonneg (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) : ∀ (l : List Bool) i, 0 ≤ wt p i l := by
  intro l
  induction l with
  | nil => intro i; simp [wt]
  | cons b l ih =>
    intro i
    simp only [wt]
    have := hp i
    refine mul_nonneg ?_ (ih _)
    split_ifs <;> linarith

/-- Survival probability: the walk from `x` stays `≥ 0` for `K` steps. -/
noncomputable def sv (p : ℕ → ℝ) (i : ℕ) (x : ℤ) (K : ℕ) : ℝ :=
  ∑ l ∈ words K, wt p i l * (if nnB x l = true then 1 else 0)

lemma sv_zero (p : ℕ → ℝ) (i : ℕ) (x : ℤ) : sv p i x 0 = if 0 ≤ x then 1 else 0 := by
  simp [sv, words, wt, nnB]

lemma sv_succ (p : ℕ → ℝ) (i : ℕ) (x : ℤ) (K : ℕ) :
    sv p i x (K + 1) = if 0 ≤ x then p i * sv p (i + 1) (x + 1) K + (1 - p i) * sv p (i + 1) (x - 1) K else 0 := by
  unfold sv
  rw [sum_words_succ]
  simp only [wt, nnB, step, ite_true, Bool.false_eq_true, ite_false]
  by_cases hx : 0 ≤ x
  · simp only [hx, decide_true, Bool.true_and, ite_true]
    rw [sum_add_distrib, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun l _ => ?_ <;> ring_nf
  · simp [hx]

lemma sv_nonneg (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (i : ℕ) (x : ℤ) (K : ℕ) : 0 ≤ sv p i x K :=
  sum_nonneg fun l _ => mul_nonneg (wt_nonneg p hp l i) (by split_ifs <;> norm_num)

lemma sv_le_one (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (i : ℕ) (x : ℤ) (K : ℕ) : sv p i x K ≤ 1 := by
  calc sv p i x K ≤ ∑ l ∈ words K, wt p i l := by
        apply sum_le_sum; intro l _
        have := wt_nonneg p hp l i
        split_ifs <;> nlinarith
    _ = 1 := sum_wt p K i

/-- **Hitting bound.** If every `p k ≥ 1/(1+r)`, `0 < r ≤ 1`, then from `x ≥ 0` the walk reaches `-1` within
`K` steps with probability at most `r^{x+1}`. -/
theorem hit_le (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hpr : ∀ k, 1 ≤ p k * (1 + r)) :
    ∀ K i (x : ℕ), 1 - sv p i x K ≤ r ^ (x + 1) := by
  intro K
  induction K with
  | zero => intro i x; rw [sv_zero, if_pos (by positivity)]; simp; positivity
  | succ K ih =>
    intro i x
    rw [sv_succ, if_pos (by positivity)]
    have h1 := ih (i + 1) (x + 1)
    -- from x - 1: if x = 0 the bound is r^0 = 1
    have h2 : 1 - sv p (i + 1) ((x : ℤ) - 1) K ≤ r ^ x := by
      rcases Nat.eq_zero_or_pos x with h0 | hpos
      · subst h0; simp [sv_nonneg p hp]
      · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        have := ih (i + 1) y
        push_cast at this ⊢
        simpa using this
    push_cast at h1
    have hpi := hp i
    have hpri := hpr i
    -- p r^{x+2} + (1-p) r^x ≤ r^{x+1}  ⟺  (1 - r)(1 - p(1+r)) ≤ 0
    have key : p i * r ^ (x + 1 + 1) + (1 - p i) * r ^ x ≤ r ^ (x + 1) := by
      have hrx : 0 ≤ r ^ x := by positivity
      have : p i * r ^ (x + 1 + 1) + (1 - p i) * r ^ x - r ^ (x + 1) = r ^ x * ((1 - r) * (1 - p i * (1 + r))) := by
        ring
      have : r ^ x * ((1 - r) * (1 - p i * (1 + r))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hrx (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      linarith
    have e : (1 : ℝ) - (p i * sv p (i + 1) ((x : ℤ) + 1) K + (1 - p i) * sv p (i + 1) ((x : ℤ) - 1) K) =
        p i * (1 - sv p (i + 1) ((x : ℤ) + 1) K) + (1 - p i) * (1 - sv p (i + 1) ((x : ℤ) - 1) K) := by ring
    rw [e]
    calc _ ≤ p i * r ^ (x + 1 + 1) + (1 - p i) * r ^ x := by
          gcongr
          · exact hpi.1
          · linarith [hpi.2]
      _ ≤ r ^ (x + 1) := key

/-- **Survival lower bound** `P(S_k ≥ 0, k ≤ K) ≥ 1 - r`. -/
theorem sv_ge (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hpr : ∀ k, 1 ≤ p k * (1 + r)) (K i : ℕ) : 1 - r ≤ sv p i 0 K := by
  have := hit_le p hp r hr0 hr1 hpr K i 0
  simp at this; linarith

/-- Survival is monotone in the starting height. -/
theorem sv_mono (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    ∀ K i (x : ℤ), sv p i x K ≤ sv p i (x + 1) K := by
  intro K
  induction K with
  | zero => intro i x; rw [sv_zero, sv_zero]; split_ifs <;> (try norm_num); omega
  | succ K ih =>
    intro i x
    rw [sv_succ, sv_succ]
    by_cases hx : 0 ≤ x
    · rw [if_pos hx, if_pos (by omega)]
      have := hp i
      have h1 := ih (i + 1) (x + 1)
      have h2 := ih (i + 1) (x - 1)
      rw [show x - 1 + 1 = x by ring] at h2
      rw [show x + 1 - 1 = x by ring]
      gcongr
      · exact this.1
      · linarith [this.2]
    · rw [if_neg hx]
      split_ifs
      · have := hp i
        exact add_nonneg (mul_nonneg this.1 (sv_nonneg p hp _ _ _))
          (mul_nonneg (by linarith [this.2]) (sv_nonneg p hp _ _ _))
      · exact le_rfl

/-- Survival two levels apart. -/
lemma sv_mono2 (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (K i : ℕ) (x : ℤ) :
    sv p i (x - 1) K ≤ sv p i (x + 1) K := by
  have h1 := sv_mono p hp K i (x - 1)
  have h2 := sv_mono p hp K i x
  rw [show x - 1 + 1 = x by ring] at h1
  linarith

/-- **Comparison.** If every `p k ≤ q`, survival is at most that of the homogeneous walk with up-probability `q`. -/
theorem sv_le_const (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1)
    (hpq : ∀ k, p k ≤ q) : ∀ K i j (x : ℤ), sv p i x K ≤ sv (fun _ => q) j x K := by
  have hq' : ∀ k, 0 ≤ (fun _ : ℕ => q) k ∧ (fun _ : ℕ => q) k ≤ 1 := fun _ => hq
  intro K
  induction K with
  | zero => intro i j x; rw [sv_zero, sv_zero]
  | succ K ih =>
    intro i j x
    rw [sv_succ, sv_succ]
    split_ifs with hx
    · have hm := sv_mono2 (fun _ => q) hq' K (j + 1) x
      have hpi := hp i
      have hA := ih (i + 1) (j + 1) (x + 1)
      have hB := ih (i + 1) (j + 1) (x - 1)
      have hA0 := sv_nonneg p hp (i + 1) (x + 1) K
      have hB0 := sv_nonneg p hp (i + 1) (x - 1) K
      calc p i * sv p (i + 1) (x + 1) K + (1 - p i) * sv p (i + 1) (x - 1) K
          ≤ p i * sv (fun _ => q) (j + 1) (x + 1) K + (1 - p i) * sv (fun _ => q) (j + 1) (x - 1) K := by
            gcongr
            · exact hpi.1
            · linarith [hpi.2]
        _ ≤ q * sv (fun _ => q) (j + 1) (x + 1) K + (1 - q) * sv (fun _ => q) (j + 1) (x - 1) K := by
            nlinarith [hpq i]
    · exact le_rfl

/-! ## The homogeneous walk -/

lemma wt_shift (q : ℝ) : ∀ (l : List Bool) (i j : ℕ), wt (fun _ => q) i l = wt (fun _ => q) j l := by
  intro l
  induction l with
  | nil => intro i j; rfl
  | cons b l ih => intro i j; simp only [wt]; rw [ih (i + 1) (j + 1)]

lemma endpt_eq (a : ℤ) (l : List Bool) : endpt a l = a + 2 * (l.count true : ℤ) - l.length := by
  induction l generalizing a with
  | nil => simp [endpt]
  | cons b l ih =>
    rw [endpt, ih]
    simp only [List.count_cons, List.length_cons]
    unfold step
    cases b <;> simp <;> ring

lemma wt_const (q : ℝ) : ∀ (l : List Bool) (i : ℕ),
    wt (fun _ => q) i l = q ^ (l.count true) * (1 - q) ^ (l.length - l.count true) := by
  intro l
  induction l with
  | nil => intro i; simp [wt]
  | cons b l ih =>
    intro i
    simp only [wt, ih]
    have hc := List.count_le_length (a := true) (l := l)
    cases b
    · simp only [Bool.false_eq_true, ite_false, List.count_cons, List.length_cons]
      simp
      rw [show l.length + 1 - l.count true = (l.length - l.count true) + 1 by omega, pow_succ]; ring
    · simp only [ite_true, List.count_cons, List.length_cons]
      simp
      ring

lemma endpt_cons (b : Bool) (l : List Bool) : endpt 0 (b :: l) = step b + endpt 0 l := by
  rw [endpt, QJump.endpt_shift, QJump.endpt_shift 0 l]; ring

/-- `𝔼 S_K = dK`. -/
lemma moment1 (q : ℝ) (K : ℕ) :
    ∑ l ∈ words K, wt (fun _ => q) 0 l * (endpt 0 l : ℝ) = (2 * q - 1) * K := by
  induction K with
  | zero => simp [words, wt, endpt]
  | succ K ih =>
    rw [sum_words_succ]
    simp only [wt, endpt_cons, step, ite_true, Bool.false_eq_true, ite_false]
    simp_rw [wt_shift q _ 1 0]
    have hs := sum_wt (fun _ => q) K 0
    simp only [Int.cast_add, Int.cast_one, Int.cast_neg]
    have : ∀ l : List Bool, q * wt (fun _ => q) 0 l * (1 + (endpt 0 l : ℝ)) +
        (1 - q) * wt (fun _ => q) 0 l * (-1 + (endpt 0 l : ℝ)) =
        (2 * q - 1) * wt (fun _ => q) 0 l + wt (fun _ => q) 0 l * (endpt 0 l : ℝ) := by intro l; ring
    rw [sum_congr rfl fun l _ => this l, sum_add_distrib, ← mul_sum, hs, ih]
    push_cast; ring

/-- `𝔼 S_K² = K + d²K(K-1)`. -/
lemma moment2 (q : ℝ) (K : ℕ) :
    ∑ l ∈ words K, wt (fun _ => q) 0 l * (endpt 0 l : ℝ) ^ 2 = K + (2 * q - 1) ^ 2 * K * (K - 1) := by
  induction K with
  | zero => simp [words, wt, endpt]
  | succ K ih =>
    rw [sum_words_succ]
    simp only [wt, endpt_cons, step, ite_true, Bool.false_eq_true, ite_false]
    simp_rw [wt_shift q _ 1 0]
    have hs := sum_wt (fun _ => q) K 0
    have h1 := moment1 q K
    simp only [Int.cast_add, Int.cast_one, Int.cast_neg]
    have : ∀ l : List Bool, q * wt (fun _ => q) 0 l * (1 + (endpt 0 l : ℝ)) ^ 2 +
        (1 - q) * wt (fun _ => q) 0 l * (-1 + (endpt 0 l : ℝ)) ^ 2 =
        wt (fun _ => q) 0 l + wt (fun _ => q) 0 l * (endpt 0 l : ℝ) ^ 2 +
          2 * (2 * q - 1) * (wt (fun _ => q) 0 l * (endpt 0 l : ℝ)) := by intro l; ring
    rw [sum_congr rfl fun l _ => this l, sum_add_distrib, sum_add_distrib, ← mul_sum, hs, ih, h1]
    push_cast; ring

/-- `𝔼|S_K| ≤ dK + √K` for `d = 2q - 1 ≥ 0`. -/
theorem abs_moment (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (hd : 0 ≤ 2 * q - 1) (K : ℕ) :
    ∑ l ∈ words K, wt (fun _ => q) 0 l * |(endpt 0 l : ℝ)| ≤ (2 * q - 1) * K + Real.sqrt K := by
  have hw : ∀ l ∈ words K, 0 ≤ wt (fun _ => q) 0 l := fun l _ => wt_nonneg _ (fun _ => hq) l 0
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (words K) (r := fun l => wt (fun _ => q) 0 l * |(endpt 0 l : ℝ)|)
    (f := fun l => wt (fun _ => q) 0 l) (g := fun l => wt (fun _ => q) 0 l * (endpt 0 l : ℝ) ^ 2) hw
    (fun l hl => mul_nonneg (hw l hl) (sq_nonneg _)) (fun l _ => by rw [mul_pow, sq_abs]; ring_nf; rfl)
  rw [sum_wt, moment2, one_mul] at hcs
  set E := ∑ l ∈ words K, wt (fun _ => q) 0 l * |(endpt 0 l : ℝ)|
  have hE : 0 ≤ E := sum_nonneg fun l hl => mul_nonneg (hw l hl) (abs_nonneg _)
  have hK : (0 : ℝ) ≤ K := by positivity
  have hsq := Real.sq_sqrt hK
  have hs0 := Real.sqrt_nonneg (K : ℝ)
  have : E ^ 2 ≤ ((2 * q - 1) * K + Real.sqrt K) ^ 2 := by
    have : (K : ℝ) + (2 * q - 1) ^ 2 * K * (K - 1) ≤ ((2 * q - 1) * K + Real.sqrt K) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hd hK) hs0, sq_nonneg (2 * q - 1)]
    linarith
  nlinarith [mul_nonneg hd hK]

/-! ## The ballot count -/

lemma confB_wide (lo hi : ℤ) : ∀ (l : List Bool) (a : ℤ), lo + l.length ≤ a → a + l.length ≤ hi →
    confB lo hi a l = true := by
  intro l
  induction l with
  | nil => intro a h1 h2; simp at h1 h2; simp [confB, h1, h2]
  | cons b l ih =>
    intro a h1 h2
    simp only [List.length_cons] at h1 h2; push_cast at h1 h2
    simp only [confB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, ih _ ?_ ?_⟩ <;> (unfold step; split_ifs <;> omega)

lemma nnB_endpt (a : ℤ) (l : List Bool) (h : nnB a l = true) : 0 ≤ endpt a l := by
  induction l generalizing a with
  | nil => simpa [nnB, endpt] using h
  | cons b l ih => simp only [nnB, Bool.and_eq_true] at h; exact ih _ h.2

/-- Walks of length `K` to `z`. -/
lemma card_end (K : ℕ) (z : ℤ) : ((words K).filter (fun l => endpt 0 l = z)).card = F K z := by
  have := BridgeReflection.free_count (-(K : ℤ)) K z K 0 (by omega) (by omega)
  rw [sub_zero] at this
  rw [← this]
  unfold cnt
  congr 1
  refine filter_congr fun l hl => ?_
  have hlen := (mem_words _ _).1 hl
  rw [confB_wide _ _ l 0 (by rw [hlen]; omega) (by rw [hlen]; omega)]
  simp

/-- Nonnegative walks of length `K` to `z ≥ 0`: `F_K(z) - F_K(z+2)`. -/
lemma card_end_nn (K : ℕ) (z : ℤ) (hz0 : 0 ≤ z) (hzK : z ≤ K) :
    (((words K).filter (fun l => nnB 0 l = true ∧ endpt 0 l = z)).card : ℤ) = F K z - F K (z + 2) := by
  have hR := reflection K (K + 1) z hz0 (by omega) K le_rfl 0 le_rfl (by omega)
  rw [show (K : ℤ) + 1 - 1 = K by ring] at hR
  have hc : ((words K).filter (fun l => nnB 0 l = true ∧ endpt 0 l = z)).card = cnt 0 K K 0 z := by
    unfold cnt
    congr 1
    refine filter_congr fun l hl => ?_
    rw [confB_eq_nnB _ l 0 (by rw [(mem_words _ _).1 hl]; omega)]
  rw [hc, hR]
  unfold R
  rw [sum_eq_single K]
  · simp
  · intro i _ hi
    have ht : (i : ℤ) - K ≠ 0 := by omega
    have hv : ∀ y : ℤ, |y| ≤ K + 2 → F K (y + 2 * ((i : ℤ) - K) * ((K : ℤ) + 1 + 1)) = 0 := by
      intro y hy
      apply F_vanish
      rcases lt_or_gt_of_ne ht with h | h
      · have : 2 * ((i : ℤ) - K) * ((K : ℤ) + 1 + 1) ≤ -(2 * ((K : ℤ) + 2)) := by nlinarith
        rw [abs_of_neg (by linarith [le_abs_self y])]
        linarith [le_abs_self y]
      · have : 2 * ((K : ℤ) + 2) ≤ 2 * ((i : ℤ) - K) * ((K : ℤ) + 1 + 1) := by nlinarith
        rw [abs_of_pos (by linarith [neg_abs_le y])]
        linarith [neg_abs_le y]
    have e1 := hv z (by rw [abs_of_nonneg hz0]; omega)
    have e2 := hv (z + 2) (by rw [abs_of_nonneg (by omega)]; omega)
    simp only [sub_zero, add_zero]
    rw [e1, e2]; simp
  · intro h; simp at h; omega

/-- **Ballot inequality** `N₊(z) (K + 2) ≤ 2 (z + 1) N(z)` for `0 ≤ z ≤ K`, with `N(z) = F_K(z)` the walks to `z` and
`N₊(z) = F_K(z) - F_K(z+2)` the nonnegative ones; it follows from `N₊(z)((K+z)/2 + 1) = N(z)(z + 1)`. -/
lemma ballot (K : ℕ) (z : ℤ) (hz0 : 0 ≤ z) :
    ((F K z : ℤ) - F K (z + 2)) * (K + 2) ≤ 2 * (z + 1) * F K z := by
  rw [F_eq, F_eq]
  by_cases he : Even (z + K)
  · have he2 : Even (z + 2 + K) := by
      rw [show z + 2 + K = (z + K) + 2 by ring]; exact he.add (by decide)
    rw [if_pos he, if_pos he2]
    obtain ⟨m, hm⟩ := he
    have hm0 : 0 ≤ m := by omega
    have e1 : (z + K) / 2 = m := by omega
    have e2 : (z + 2 + K) / 2 = m + 1 := by omega
    rw [e1, e2]
    unfold ch
    rw [if_pos hm0, if_pos (by omega), show (m + 1).toNat = m.toNat + 1 by omega]
    set k := m.toNat with hk
    have hkm : (k : ℤ) = m := Int.toNat_of_nonneg hm0
    have hsucc := Nat.choose_succ_right_eq K k
    by_cases hkK : k ≤ K
    · have hz : ((K.choose (k + 1) : ℕ) : ℤ) * (k + 1) = (K.choose k : ℤ) * ((K : ℤ) - k) := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hsucc
        push_cast [Nat.cast_sub hkK] at this; linarith
      -- (C_k - C_{k+1})(k+1) = C_k (z+1), and K + 2 ≤ 2(k+1)
      have hid : ((K.choose k : ℤ) - K.choose (k + 1)) * (k + 1) = (K.choose k : ℤ) * (z + 1) := by
        nlinarith
      have hpos : (0 : ℤ) ≤ (K.choose k : ℤ) - K.choose (k + 1) ∨ (K.choose k : ℤ) - K.choose (k + 1) < 0 :=
        le_or_gt _ _
      have hC : (0 : ℤ) ≤ K.choose k := by positivity
      rcases hpos with hp | hn
      · nlinarith
      · nlinarith
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have he2 : ¬ Even (z + 2 + K) := by
      intro h; apply he; obtain ⟨r, hr⟩ := h; exact ⟨r - 1, by omega⟩
    rw [if_neg he, if_neg he2]; simp

/-- The common weight of the words to `z`. -/
noncomputable def cw (q : ℝ) (K : ℕ) (z : ℤ) : ℝ :=
  q ^ ((z + K) / 2).toNat * (1 - q) ^ (K - ((z + K) / 2).toNat)

lemma wt_fiber (q : ℝ) (K : ℕ) (l : List Bool) (hl : l ∈ words K) (z : ℤ) (hz : endpt 0 l = z) :
    wt (fun _ => q) 0 l = cw q K z := by
  have hlen := (mem_words _ _).1 hl
  have he := endpt_eq 0 l
  rw [hlen, hz] at he
  have hc : l.count true = ((z + K) / 2).toNat := by omega
  rw [wt_const, cw, hlen, hc]

/-- `(K + 2) P(S_k ≥ 0, k ≤ K) ≤ 2 𝔼(|S_K| + 1)` for the homogeneous walk. -/
theorem sv_le_abs (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (K : ℕ) :
    ((K : ℝ) + 2) * sv (fun _ => q) 0 0 K ≤
      2 * ∑ l ∈ words K, wt (fun _ => q) 0 l * (|(endpt 0 l : ℝ)| + 1) := by
  have hmaps : ∀ l ∈ words K, endpt 0 l ∈ Icc (-(K : ℤ)) K := by
    intro l hl
    have he := endpt_eq 0 l
    have hc := List.count_le_length (a := true) (l := l)
    rw [(mem_words _ _).1 hl] at he hc
    rw [mem_Icc]; omega
  unfold sv
  rw [mul_sum, mul_sum, ← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps]
  apply sum_le_sum
  intro z hz
  rw [mem_Icc] at hz
  set fib := (words K).filter (fun l => endpt 0 l = z) with hfib
  have hw : ∀ l ∈ fib, wt (fun _ => q) 0 l = cw q K z := fun l hl =>
    wt_fiber q K l (mem_filter.1 hl).1 z (mem_filter.1 hl).2
  have hcw : 0 ≤ cw q K z := by unfold cw; have := hq; exact mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (by linarith) _)
  have hL : ∑ l ∈ fib, ((K : ℝ) + 2) * (wt (fun _ => q) 0 l * (if nnB 0 l = true then 1 else 0)) =
      ((K : ℝ) + 2) * cw q K z * ((fib.filter (fun l => nnB 0 l = true)).card : ℝ) := by
    rw [sum_congr rfl fun l hl => by rw [hw l hl]]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have hR : ∑ l ∈ fib, 2 * (wt (fun _ => q) 0 l * (|(endpt 0 l : ℝ)| + 1)) =
      2 * cw q K z * (|(z : ℝ)| + 1) * (fib.card : ℝ) := by
    rw [sum_congr rfl fun l hl => by rw [hw l hl, (mem_filter.1 hl).2], sum_const, nsmul_eq_mul]; ring
  rw [hL, hR]
  have hN : (fib.card : ℝ) = F K z := by rw [hfib, card_end]
  have hNp : fib.filter (fun l => nnB 0 l = true) = (words K).filter (fun l => nnB 0 l = true ∧ endpt 0 l = z) := by
    rw [hfib, filter_filter]; congr 1; ext l; tauto
  rw [hNp, hN]
  by_cases hz0 : 0 ≤ z
  · have hb := ballot K z hz0
    have hc := card_end_nn K z hz0 hz.2
    have hb' : (((words K).filter (fun l => nnB 0 l = true ∧ endpt 0 l = z)).card : ℝ) * ((K : ℝ) + 2) ≤
        2 * ((z : ℝ) + 1) * F K z := by
      have : (((words K).filter (fun l => nnB 0 l = true ∧ endpt 0 l = z)).card : ℤ) * ((K : ℤ) + 2) ≤
          2 * (z + 1) * F K z := by rw [hc]; exact hb
      exact_mod_cast this
    rw [abs_of_nonneg (by exact_mod_cast hz0)]
    nlinarith
  · have : (words K).filter (fun l => nnB 0 l = true ∧ endpt 0 l = z) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro l _ ⟨h1, h2⟩
      have := nnB_endpt 0 l h1
      omega
    rw [this, card_empty]
    simp only [Nat.cast_zero, mul_zero]
    have : (0 : ℝ) ≤ F K z := by positivity
    positivity

/-- `d = 2q - 1 = tanh(a/2) ≤ a/2` for `q = 1/(1 + e^{-a})`, `a ≥ 0`. -/
lemma drift_le (a : ℝ) (ha : 0 ≤ a) : 2 * (1 / (1 + Real.exp (-a))) - 1 ≤ a / 2 := by
  set g : ℝ → ℝ := fun x => x * (1 + Real.exp (-x)) - 2 * (1 - Real.exp (-x))
  have hd : ∀ x, HasDerivAt g (1 - Real.exp (-x) - x * Real.exp (-x)) x := by
    intro x
    have he : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have := ((hasDerivAt_id x).mul (he.const_add 1)).sub (he.const_sub 1 |>.const_mul 2)
    convert this using 1
    · funext y; simp only [g, Pi.sub_apply, Pi.mul_apply, id]
    · simp only [id]; ring
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) (fun x => by
    rw [(hd x).deriv]
    have h1 := Real.add_one_le_exp x
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-x)
    nlinarith)
  have hg := hmono ha
  simp only [g, neg_zero, Real.exp_zero] at hg
  have hu := Real.exp_pos (-a)
  rw [show 2 * (1 / (1 + Real.exp (-a))) - 1 = (1 - Real.exp (-a)) / (1 + Real.exp (-a)) by field_simp; ring,
    div_le_iff₀ (by positivity)]
  nlinarith

/-- **Lemma `lem:survival`(a), finite horizon.** For the walk with `P(up) = 1/(1 + e^{-a})`, `a ≥ 0`, and `K ≥ 1`,
`P(S_k ≥ 0, 0 ≤ k ≤ K) ≤ a + 4/√K`. -/
theorem survival_upper (a : ℝ) (ha : 0 ≤ a) (K : ℕ) (hK : 1 ≤ K) (i : ℕ) :
    sv (fun _ => 1 / (1 + Real.exp (-a))) i 0 K ≤ a + 4 / Real.sqrt K := by
  set q := 1 / (1 + Real.exp (-a)) with hqdef
  have hu := Real.exp_pos (-a)
  have hu1 : Real.exp (-a) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hq : 0 ≤ q ∧ q ≤ 1 := ⟨by positivity, by rw [hqdef, div_le_one (by positivity)]; linarith⟩
  have hd0 : 0 ≤ 2 * q - 1 := by
    rw [hqdef, show 2 * (1 / (1 + Real.exp (-a))) - 1 = (1 - Real.exp (-a)) / (1 + Real.exp (-a)) by
      field_simp; ring]
    exact div_nonneg (by linarith) (by positivity)
  have hd := drift_le a ha
  rw [← hqdef] at hd
  have hshift : sv (fun _ => q) i 0 K = sv (fun _ => q) 0 0 K := by
    unfold sv; simp_rw [wt_shift q _ i 0]
  rw [hshift]
  have h1 := sv_le_abs q hq K
  have h2 := abs_moment q hq hd0 K
  have h3 : ∑ l ∈ words K, wt (fun _ => q) 0 l * (|(endpt 0 l : ℝ)| + 1) =
      ∑ l ∈ words K, wt (fun _ => q) 0 l * |(endpt 0 l : ℝ)| + 1 := by
    have h3' : ∑ l ∈ words K, wt (fun _ => q) 0 l * (|(endpt 0 l : ℝ)| + 1) =
        ∑ l ∈ words K, wt (fun _ => q) 0 l * |(endpt 0 l : ℝ)| + ∑ l ∈ words K, wt (fun _ => q) 0 l := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    rw [h3', sum_wt]
  rw [h3] at h1
  -- s = √K ≥ 1
  set s := Real.sqrt K with hs
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs1 : 1 ≤ s := by rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hK1
  have hss : s ^ 2 = K := Real.sq_sqrt (by positivity)
  have hsv := sv_nonneg (fun _ => q) (fun _ => hq) 0 0 K
  have key : ((K : ℝ) + 2) * sv (fun _ => q) 0 0 K ≤ ((K : ℝ) + 2) * (a + 4 / s) := by
    have : (2 : ℝ) * ((2 * q - 1) * K + s + 1) ≤ ((K : ℝ) + 2) * (a + 4 / s) := by
      have e : ((K : ℝ) + 2) * (4 / s) = 4 * s + 8 / s := by rw [← hss]; field_simp; ring
      have h8 : 0 ≤ 8 / s := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ 2 * K by positivity)]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end Staircase.Survival
