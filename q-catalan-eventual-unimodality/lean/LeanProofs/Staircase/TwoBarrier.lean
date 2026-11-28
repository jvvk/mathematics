/-
Staircase unimodality, Route 10 (3.2): the two-barrier bound for a ±1 bridge.
For an m-step walk from 0 conditioned to end at an attainable d with 2|d| ≤ M (M ≥ 1),
  P(max_{k ≤ m} |S_k| ≥ M | S_m = d) ≤ 2 exp(-M²/(m+1)).
Count form: with all = cnt (-m) m m 0 d (every word to d) and C = cnt (-M+1) (M-1) m 0 d
(words staying strictly inside (-M, M)), all - C ≤ F_m(2M - d) + F_m(2M + d). The proof
combines one-barrier reflection (`BridgeReflection.hit_count`) at M and, via the flip x ↦ -x,
at -M, with a union bound, then the ratio bound `BinomBounds.p_ratio_le` through
F_m(y) = 2^m p_m(y).
-/
import LeanProofs.Staircase.BridgeReflection
import LeanProofs.Staircase.BinomBounds

namespace Staircase.TwoBarrier

open Finset Staircase.Reflection Staircase.BridgeReflection Staircase.BinomBounds

/-! ### Walk-count lemmas -/

/-- A walk of length `|l|` from `a` cannot leave `[a - |l|, a + |l|]`. -/
lemma confB_of_wide (lo hi : ℤ) :
    ∀ (l : List Bool) (a : ℤ), lo + l.length ≤ a → a + l.length ≤ hi → confB lo hi a l = true := by
  intro l
  induction l with
  | nil => intro a h1 h2; simp only [confB, decide_eq_true_eq]; simp at h1 h2; omega
  | cons b l ih =>
    intro a h1 h2
    simp only [List.length_cons] at h1 h2
    push_cast at h1 h2
    simp only [confB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, ih _ ?_ ?_⟩ <;> cases b <;> simp [step] <;> omega

/-- Staying in `[lo, hi]` is staying in `[lo, hi']` and in `[lo', hi]`,
for `lo' ≤ lo` and `hi ≤ hi'`. -/
lemma confB_and {lo hi lo' hi' : ℤ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    ∀ (l : List Bool) (a : ℤ),
      confB lo hi a l = true ↔ (confB lo hi' a l = true ∧ confB lo' hi a l = true) := by
  intro l
  induction l with
  | nil => intro a; simp only [confB, decide_eq_true_eq]; constructor <;> intro h <;> omega
  | cons b l ih =>
    intro a
    simp only [confB, Bool.and_eq_true, decide_eq_true_eq, ih]
    have hc : (lo ≤ a ∧ a ≤ hi) ↔ ((lo ≤ a ∧ a ≤ hi') ∧ (lo' ≤ a ∧ a ≤ hi)) := by
      constructor <;> intro h <;> omega
    rw [hc]
    tauto

/-- Flip symmetry `x ↦ -x` of strip counts. -/
lemma cnt_flip (lo hi : ℤ) (L : ℕ) :
    ∀ a x : ℤ, cnt lo hi L a x = cnt (-hi) (-lo) L (-a) (-x) := by
  induction L with
  | zero =>
    intro a x
    rw [cnt_zero, cnt_zero]
    congr 1
    apply propext
    constructor <;> intro h <;> omega
  | succ L ih =>
    intro a x
    rw [cnt_succ, cnt_succ, ih (a + 1), ih (a - 1)]
    have hc : (lo ≤ a ∧ a ≤ hi) ↔ (-hi ≤ -a ∧ -a ≤ -lo) := by constructor <;> intro h <;> omega
    by_cases h : lo ≤ a ∧ a ≤ hi
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true (hc.mp h)), show -(a + 1) = -a - 1 by ring,
        show -(a - 1) = -a + 1 by ring, add_comm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hc.mpr h')))]

/-- Union bound on counts: words leaving `(-M, M)` are at most those reaching `M` plus those
reaching `-M`. Here `all = cnt (-m) m m 0 d` counts every word to `d`. -/
lemma union_bound (m : ℕ) (M d : ℤ) :
    (cnt (-m) m m 0 d : ℤ) + cnt (-M + 1) (M - 1) m 0 d ≥
      cnt (-m) (M - 1) m 0 d + cnt (-M + 1) m m 0 d := by
  by_cases hM : M ≤ m + 1
  · -- the two-barrier set is the intersection, and the union lies in all words to `d`
    set A := (words m).filter (fun l => confB (-m) (M - 1) 0 l = true ∧ endpt 0 l = d)
    set B := (words m).filter (fun l => confB (-M + 1) m 0 l = true ∧ endpt 0 l = d)
    set U := (words m).filter (fun l => confB (-m) m 0 l = true ∧ endpt 0 l = d)
    set C := (words m).filter (fun l => confB (-M + 1) (M - 1) 0 l = true ∧ endpt 0 l = d)
    have hC : C = A ∩ B := by
      ext l
      simp only [C, A, B, mem_filter, mem_inter]
      rw [confB_and (lo := -M + 1) (hi := M - 1) (lo' := -m) (hi' := m) (by omega) (by omega)]
      tauto
    have hU : A ∪ B ⊆ U := by
      intro l hl
      simp only [A, B, U, mem_union, mem_filter] at hl ⊢
      have hlen : l.length = m := by
        rcases hl with h | h <;> exact (mem_words m l).mp h.1
      refine ⟨by rcases hl with h | h <;> exact h.1,
        confB_of_wide _ _ l 0 (by rw [hlen]; simp) (by rw [hlen]; simp),
        by rcases hl with h | h <;> exact h.2.2⟩
    have h1 := card_union_add_card_inter A B
    have h2 := card_le_card hU
    rw [← hC] at h1
    show ((U.card : ℕ) : ℤ) + (C.card : ℤ) ≥ (A.card : ℤ) + (B.card : ℤ)
    omega
  · -- `M - 1 ≥ m`: no word of length `m` reaches `±M`, so the two-barrier count is everything
    have hall : cnt (-M + 1) (M - 1) m 0 d = cnt (-m) m m 0 d := by
      unfold cnt
      congr 1
      ext l
      simp only [mem_filter, mem_words]
      constructor
      · rintro ⟨hl, -, he⟩
        exact ⟨hl, confB_of_wide _ _ l 0 (by rw [hl]; simp) (by rw [hl]; simp), he⟩
      · rintro ⟨hl, -, he⟩
        exact ⟨hl, confB_of_wide _ _ l 0 (by rw [hl]; omega) (by rw [hl]; omega), he⟩
    have hA : cnt (-m) (M - 1) m 0 d ≤ cnt (-m) m m 0 d := by
      unfold cnt
      refine card_le_card (fun l hl => ?_)
      simp only [mem_filter, mem_words] at hl ⊢
      exact ⟨hl.1, confB_of_wide _ _ l 0 (by rw [hl.1]; simp) (by rw [hl.1]; simp), hl.2.2⟩
    have hB : cnt (-M + 1) m m 0 d ≤ cnt (-m) m m 0 d := by
      unfold cnt
      refine card_le_card (fun l hl => ?_)
      simp only [mem_filter, mem_words] at hl ⊢
      exact ⟨hl.1, confB_of_wide _ _ l 0 (by rw [hl.1]; simp) (by rw [hl.1]; simp), hl.2.2⟩
    rw [hall]
    omega

/-- **(3.2), count form.** For `M ≥ 1`, `|d| ≤ m` and `2|d| ≤ M`, the words of length `m`
from 0 to `d` that reach `M` or `-M` number at most `F_m(2M - d) + F_m(2M + d)`. -/
theorem two_barrier_count (m : ℕ) (M d : ℤ) (hM : 1 ≤ M) (hd : 2 * |d| ≤ M) (hdm : |d| ≤ m) :
    (cnt (-m) m m 0 d : ℤ) - cnt (-M + 1) (M - 1) m 0 d ≤ F m (2 * M - d) + F m (2 * M + d) := by
  rw [abs_le] at hdm
  have hd1 : -M ≤ 2 * d := by linarith [neg_abs_le d]
  have hd2 : 2 * d ≤ M := by linarith [le_abs_self d]
  have hup := hit_count m M d (by omega) (by omega) (by omega)
  have hlow := hit_count m M (-d) (by omega) (by omega) (by omega)
  have hflipB : cnt (-M + 1) m m 0 d = cnt (-m) (M - 1) m 0 (-d) := by
    rw [cnt_flip]; simp only [neg_neg, neg_add_rev, neg_zero]; ring_nf
  have hall : cnt (-m) m m 0 (-d) = cnt (-m) m m 0 d := by
    rw [free_count _ _ _ m 0 (by simp) (by simp), free_count _ _ _ m 0 (by simp) (by simp),
      show -d - 0 = -(d - 0) by ring, F_symm]
  have hU := union_bound m M d
  rw [hflipB] at hU
  rw [hall, show 2 * M - -d = 2 * M + d by ring] at hlow
  linarith

/-! ### From counts to probabilities -/

/-- `F_m(y) = 2^m p_m(y)`. -/
lemma F_eq_p (m : ℕ) (y : ℤ) : (F m y : ℝ) = 2 ^ m * p m y := by
  by_cases hA : Attainable m y
  · obtain ⟨k, hk, rfl⟩ := exists_of_attainable hA
    rw [p_two_mul_sub hk, F_eq, ite_eq_left_of_eq_true _ _ (eq_true ⟨k, by ring⟩),
      show (2 * (k : ℤ) - m + m) / 2 = k by omega]
    unfold ch
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by positivity)), Int.toNat_natCast]
    field_simp
  · simp only [p, hA, ite_false, mul_zero, Nat.cast_eq_zero]
    by_cases hy : |y| ≤ m
    · have hne : ¬ Even (y + m) := fun he => hA ⟨hy, by rwa [add_comm]⟩
      rw [F_eq, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · exact F_vanish m y (by omega)

/-- `p_m(2M - d) / p_m(d) ≤ exp(-M²/(m+1))` for attainable `d` with `2|d| ≤ M`. -/
lemma reflect_ratio {m : ℕ} {M d : ℤ} (hM : 0 ≤ M) (hd : 2 * |d| ≤ M) (hA : Attainable m d) :
    p m (2 * M - d) / p m d ≤ Real.exp (-((M : ℝ) ^ 2 / (m + 1))) := by
  set w : ℤ := |d| with hw
  have hpw : p m d = p m w := by
    rcases abs_cases d with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hw, h]
    · rw [hw, h, p_neg]
  have hAw : Attainable m w := by
    rcases abs_cases d with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hw, h]; exact hA
    · rw [hw, h]
      obtain ⟨h1, r, hr⟩ := hA
      exact ⟨by rwa [abs_neg], ⟨m - r, by omega⟩⟩
  have hw0 : 0 ≤ w := abs_nonneg d
  have hwd : 2 * M - d ≥ w := by rcases abs_cases d with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rw [hpw]
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  -- exponent comparison: ((2M-d)² - w²) / (2(m+1)) ≥ M²/(m+1)
  have hexp : Real.exp (-((((2 * M - d : ℤ) : ℝ) ^ 2 - (w : ℝ) ^ 2) / (2 * (m + 1)))) ≤
      Real.exp (-((M : ℝ) ^ 2 / (m + 1))) := by
    apply Real.exp_le_exp.mpr
    have hw2 : (w : ℝ) ^ 2 = (d : ℝ) ^ 2 := by
      rw [hw]; push_cast; exact sq_abs (d : ℝ)
    have hdM : 2 * (d : ℝ) ≤ M := by
      have : 2 * d ≤ M := by rcases abs_cases d with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      exact_mod_cast this
    have hM0 : (0 : ℝ) ≤ M := by exact_mod_cast hM
    have key : 2 * (M : ℝ) ^ 2 ≤ ((2 * M - d : ℤ) : ℝ) ^ 2 - (w : ℝ) ^ 2 := by
      rw [hw2]; push_cast; nlinarith
    rw [neg_le_neg_iff, div_le_div_iff₀ hm1 (by positivity)]
    nlinarith
  by_cases hv : Attainable m (2 * M - d)
  · exact (p_ratio_le hw0 hwd hAw hv).trans hexp
  · simp only [p, hv, ite_false, zero_div]
    exact (Real.exp_pos _).le

lemma p_pos_of_attainable {m : ℕ} {d : ℤ} (hA : Attainable m d) : 0 < p m d := by
  obtain ⟨k, hk, rfl⟩ := exists_of_attainable hA
  rw [p_two_mul_sub hk]
  have : 0 < m.choose k := Nat.choose_pos hk
  positivity

/-- **(3.2), probability form.** For `M ≥ 1` and attainable `d` with `2|d| ≤ M`,
`P(max_{k ≤ m} |S_k| ≥ M | S_m = d) = (all - C)/all ≤ 2 exp(-M²/(m+1))`,
where `all = cnt (-m) m m 0 d` counts the words to `d` and `C = cnt (-M+1) (M-1) m 0 d`
those staying in `(-M, M)`. -/
theorem two_barrier (m : ℕ) (M d : ℤ) (hM : 1 ≤ M) (hd : 2 * |d| ≤ M) (hA : Attainable m d) :
    ((cnt (-m) m m 0 d : ℝ) - cnt (-M + 1) (M - 1) m 0 d) / cnt (-m) m m 0 d ≤
      2 * Real.exp (-((M : ℝ) ^ 2 / (m + 1))) := by
  have hcount := two_barrier_count m M d hM hd hA.1
  have hcountR : (cnt (-m) m m 0 d : ℝ) - cnt (-M + 1) (M - 1) m 0 d ≤
      (F m (2 * M - d) : ℝ) + F m (2 * M + d) := by exact_mod_cast hcount
  have hall : (cnt (-m) m m 0 d : ℝ) = 2 ^ m * p m d := by
    rw [← F_eq_p, free_count _ _ _ m 0 (by simp) (by simp), sub_zero]
  have hp := p_pos_of_attainable hA
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hpos : (0 : ℝ) < cnt (-m) m m 0 d := by rw [hall]; positivity
  -- the two reflected ratios
  have r1 := reflect_ratio (by omega) hd hA
  have hA' : Attainable m (-d) := by
    obtain ⟨h1, r, hr⟩ := hA
    exact ⟨by rwa [abs_neg], ⟨m - r, by omega⟩⟩
  have r2 := reflect_ratio (M := M) (d := -d) (by omega) (by rwa [abs_neg]) hA'
  rw [p_neg, show 2 * M - -d = -(-(2 * M) - d) by ring, p_neg] at r2
  have hF2 : (F m (2 * M + d) : ℝ) = 2 ^ m * p m (-(2 * M) - d) := by
    rw [F_eq_p, show 2 * M + d = -(-(2 * M) - d) by ring, p_neg]
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hp] at r1 r2
  rw [F_eq_p, hF2] at hcountR
  rw [hall]
  nlinarith [mul_le_mul_of_nonneg_left r1 h2.le, mul_le_mul_of_nonneg_left r2 h2.le]

end Staircase.TwoBarrier
