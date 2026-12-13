import Mathlib

/-!
Theorem 7.2, the comparison of two weight sequences on `{0, …, K}` (`q_j > 0`, `p_j ≥ 0`).

* `mean_le_of_antitone`: if `p_j / q_j` does not increase, the mean of `j` under `p` is at most the
  mean under `q` (both normalised).
* `second_moment_le`: if `p_j / q_j` is log-concave without internal zeros and the means agree, the
  second moment under `p` is at most that under `q` (Section 7, proof of Theorem 7.2; the case
  `w(j) = -j^2` of Yu 2010, Lemma 1 and Thm. 12, proved here).
Means are compared cross-multiplied, so no division is needed.
-/

open Finset

namespace HLUnimodal

variable {K : ℕ} {p q : ℕ → ℝ}

/-- `Σ p_j j · Σ q ≤ Σ q_j j · Σ p` when `p_j q_i ≤ p_i q_j` for `i ≤ j` (antitone ratio). -/
theorem mean_le_of_antitone (K : ℕ) (p q : ℕ → ℝ)
    (hratio : ∀ i j, i ≤ j → p j * q i ≤ p i * q j) :
    (∑ j ∈ range (K + 1), p j * j) * (∑ i ∈ range (K + 1), q i)
      ≤ (∑ j ∈ range (K + 1), q j * j) * (∑ i ∈ range (K + 1), p i) := by
  -- Σ_{i,j} p_j q_i (j - i) ≤ 0: pair (i,j) with (j,i)
  have h : ∀ i j : ℕ, (p j * q i - p i * q j) * ((j : ℝ) - i) ≤ 0 := by
    intro i j
    rcases le_total i j with hij | hij
    · have := hratio i j hij
      have : (0 : ℝ) ≤ (j : ℝ) - i := by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith
      nlinarith
    · have := hratio j i hij
      have : (j : ℝ) - i ≤ 0 := by
        have : (j : ℝ) ≤ i := by exact_mod_cast hij
        linarith
      nlinarith
  set f : ℕ → ℕ → ℝ := fun j i ↦ (j : ℝ) * (p j * q i - q j * p i) with hf
  have hS : (∑ j ∈ range (K + 1), p j * j) * (∑ i ∈ range (K + 1), q i)
      - (∑ j ∈ range (K + 1), q j * j) * (∑ i ∈ range (K + 1), p i)
      = ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), f j i := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro j _
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    simp only [hf]; ring
  have hS' : ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), f j i
      = ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), f i j := sum_comm
  have h2 : 2 * ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), f j i
      = ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), (p j * q i - p i * q j) * ((j : ℝ) - i) := by
    rw [two_mul]
    nth_rewrite 2 [hS']
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro j _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _
    simp only [hf]; ring
  have hsum : ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), (p j * q i - p i * q j) * ((j : ℝ) - i)
        ≤ 0 :=
    sum_nonpos fun j _ ↦ sum_nonpos fun i _ ↦ h i j
  linarith

/-- For a log-concave sequence, positive on `[0, b]`, the ratios `ρ_{k+1}/ρ_k` do not increase. -/
lemma lc_ratio_anti {ρ : ℕ → ℝ} (hlc : ∀ j, ρ j * ρ (j + 2) ≤ ρ (j + 1) ^ 2) {b : ℕ}
    (hpos : ∀ j ≤ b, 0 < ρ j) (i : ℕ) : ∀ k, i ≤ k → k + 1 ≤ b → ρ (k + 1) * ρ i ≤ ρ (i + 1) *
        ρ k := by
  intro k hik
  induction k, hik using Nat.le_induction with
  | base => intro _; rw [mul_comm]
  | succ k hik ih =>
    intro hk
    have ih' := ih (by omega)
    have l := hlc k
    have hk0 := hpos k (by omega)
    have hk1 := hpos (k + 1) (by omega)
    have hi0 := hpos i (by omega)
    have : (ρ (k + 1 + 1) * ρ i) * (ρ k * ρ (k + 1)) ≤ (ρ (i + 1) * ρ (k + 1)) *
        (ρ k * ρ (k + 1)) := by
      have e1 : (ρ (k + 1 + 1) * ρ i) * (ρ k * ρ (k + 1)) = (ρ k * ρ (k + 2)) *
          (ρ (k + 1) * ρ i) := by ring
      have e2 : (ρ (i + 1) * ρ (k + 1)) * (ρ k * ρ (k + 1)) = ρ (k + 1) ^ 2 *
          (ρ (i + 1) * ρ k) := by ring
      rw [e1, e2]
      exact mul_le_mul l ih' (mul_nonneg hk1.le hi0.le) (sq_nonneg _)
    exact le_of_mul_le_mul_right this (mul_pos hk0 hk1)

/-- Either `ρ` does not drop below `ρ a` by `j`, or it drops somewhere in `[a, j)`. -/
lemma ge_or_drop (ρ : ℕ → ℝ) (a : ℕ) : ∀ j, a ≤ j → ρ a ≤ ρ j ∨ ∃ i, a ≤ i ∧ i < j ∧ ρ (i + 1) <
    ρ i := by
  intro j haj
  induction j, haj using Nat.le_induction with
  | base => left; exact le_rfl
  | succ j haj ih =>
    rcases ih with h | ⟨i, h1, h2, h3⟩
    · rcases le_or_gt (ρ j) (ρ (j + 1)) with h' | h'
      · left; linarith
      · right; exact ⟨j, haj, by omega, h'⟩
    · right; exact ⟨i, h1, by omega, h3⟩

/-- Superlevel sets of a log-concave sequence without internal zeros are intervals. -/
lemma lc_threshold {ρ : ℕ → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hlc : ∀ j, ρ j * ρ (j + 2) ≤ ρ (j + 1) ^ 2)
    (hinit : ∀ j, 0 < ρ (j + 1) → 0 < ρ j) {a j b : ℕ} (haj : a ≤ j) (hjb : j ≤ b) {c : ℝ}
    (ha : c ≤ ρ a) (hb : c ≤ ρ b) : c ≤ ρ j := by
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (hρ j)
  have hpos : ∀ i ≤ b, 0 < ρ i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => linarith
    | of_succ k _ ih => exact hinit k ih
  by_contra hj
  push Not at hj
  rcases ge_or_drop ρ a j haj with h | ⟨i, hai, hij, hdrop⟩
  · linarith
  · -- from i on, ρ decreases strictly, so ρ b ≤ ρ j
    have hdec : ∀ k, i ≤ k → k + 1 ≤ b → ρ (k + 1) < ρ k := by
      intro k hik hkb
      have := lc_ratio_anti hlc hpos i k hik hkb
      have hk := hpos k (by omega)
      have hi := hpos i (by omega)
      by_contra hc'; push Not at hc'
      nlinarith [mul_lt_mul_of_pos_right hdrop hk]
    have : ∀ k, j ≤ k → k ≤ b → ρ k ≤ ρ j := by
      intro k hjk
      induction k, hjk using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ k hjk ih => intro hkb; exact (hdec k (by omega) hkb).le.trans (ih (by omega))
    linarith [this b hjb le_rfl]

/-- **Second moments.** If `p = ρ q` with `ρ` log-concave without internal zeros, `q > 0` on
`[0, K]`, and the normalised means agree, then the normalised second moment under `p` is at most the
one under `q`. -/
theorem second_moment_le (K : ℕ) (p q ρ : ℕ → ℝ) (hq : ∀ j ≤ K, 0 < q j) (hρ : ∀ j, 0 ≤ ρ j)
    (hlc : ∀ j, ρ j * ρ (j + 2) ≤ ρ (j + 1) ^ 2) (hinit : ∀ j, 0 < ρ (j + 1) → 0 < ρ j)
    (hp : ∀ j, p j = ρ j * q j)
    (hmean : (∑ j ∈ range (K + 1), p j * j) * (∑ i ∈ range (K + 1), q i)
      = (∑ j ∈ range (K + 1), q j * j) * (∑ i ∈ range (K + 1), p i)) :
    (∑ j ∈ range (K + 1), p j * (j : ℝ) ^ 2) * (∑ i ∈ range (K + 1), q i)
      ≤ (∑ j ∈ range (K + 1), q j * (j : ℝ) ^ 2) * (∑ i ∈ range (K + 1), p i) := by
  set P := ∑ i ∈ range (K + 1), p i with hP
  set Q := ∑ i ∈ range (K + 1), q i with hQ
  have hQ0 : 0 < Q := sum_pos (fun j hj ↦ hq j (by simp at hj; omega)) (by simp)
  set d : ℕ → ℝ := fun j ↦ p j * Q - q j * P with hd
  have hd0 : ∑ j ∈ range (K + 1), d j = 0 := by
    simp only [hd, sum_sub_distrib, ← sum_mul, ← hP, ← hQ]; ring
  have hd1 : ∑ j ∈ range (K + 1), d j * j = 0 := by
    simp only [hd, sub_mul, sum_sub_distrib]
    have e1 : ∑ j ∈ range (K + 1), p j * Q * (j : ℝ) = (∑ j ∈ range (K + 1), p j * j) * Q := by
      rw [sum_mul]; apply sum_congr rfl; intro j _; ring
    have e2 : ∑ j ∈ range (K + 1), q j * P * (j : ℝ) = (∑ j ∈ range (K + 1), q j * j) * P := by
      rw [sum_mul]; apply sum_congr rfl; intro j _; ring
    rw [e1, e2, hmean]; ring
  -- the set where d ≥ 0
  set S := (range (K + 1)).filter (fun j ↦ 0 ≤ d j) with hS
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ∑ j ∈ range (K + 1), d j < 0 := by
      apply sum_neg
      · intro j hj
        by_contra h; push Not at h
        have : j ∈ S := by rw [hS, mem_filter]; exact ⟨hj, h⟩
        rw [hne] at this; simp at this
      · simp
    linarith
  set j1 := S.min' hSne
  set j2 := S.max' hSne
  have hj1 : j1 ∈ S := S.min'_mem hSne
  have hj2 : j2 ∈ S := S.max'_mem hSne
  have hjK : j2 ≤ K := by have := (mem_filter.mp hj2).1; simp at this; omega
  -- d_j ≥ 0 ↔ (P/Q) q_j ≤ p_j, i.e. P/Q ≤ ρ_j where q_j > 0
  have dge : ∀ j ≤ K, 0 ≤ d j ↔ P / Q ≤ ρ j := by
    intro j hj
    have hqj := hq j hj
    simp only [hd, hp j]
    rw [div_le_iff₀ hQ0, sub_nonneg]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have key : ∀ j ∈ range (K + 1), d j * (((j : ℝ) - j1) * ((j : ℝ) - j2)) ≤ 0 := by
    intro j hj
    have hjK' : j ≤ K := by simp at hj; omega
    rcases lt_or_ge j j1 with h1 | h1
    · -- j ∉ S, so d j < 0
      have hns : ¬ 0 ≤ d j := by
        intro h
        have : j ∈ S := by rw [hS, mem_filter]; exact ⟨hj, h⟩
        have := S.min'_le j this
        omega
      push Not at hns
      have : (0 : ℝ) ≤ ((j : ℝ) - j1) * ((j : ℝ) - j2) := by
        have a1 : (j : ℝ) < j1 := by exact_mod_cast h1
        have a2 : (j1 : ℝ) ≤ j2 := by exact_mod_cast S.min'_le j2 hj2
        nlinarith
      nlinarith
    rcases le_or_gt j j2 with h2 | h2
    · -- inside: d j ≥ 0
      have hin : 0 ≤ d j := by
        rw [dge j hjK']
        have a := (dge j1 (by have := (mem_filter.mp hj1).1; simp at this; omega)).mp
            (mem_filter.mp hj1).2
        have b := (dge j2 hjK).mp (mem_filter.mp hj2).2
        exact lc_threshold hρ hlc hinit h1 h2 a b
      have : ((j : ℝ) - j1) * ((j : ℝ) - j2) ≤ 0 := by
        have a1 : (j1 : ℝ) ≤ j := by exact_mod_cast h1
        have a2 : (j : ℝ) ≤ j2 := by exact_mod_cast h2
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hin this
    · have hns : ¬ 0 ≤ d j := by
        intro h
        have : j ∈ S := by rw [hS, mem_filter]; exact ⟨hj, h⟩
        have := S.le_max' j this
        omega
      push Not at hns
      have : (0 : ℝ) ≤ ((j : ℝ) - j1) * ((j : ℝ) - j2) := by
        have a1 : (j2 : ℝ) < j := by exact_mod_cast h2
        have a2 : (j1 : ℝ) ≤ j2 := by exact_mod_cast S.min'_le j2 hj2
        nlinarith
      nlinarith
  have hsum := sum_nonpos key
  have expand : ∑ j ∈ range (K + 1), d j * (((j : ℝ) - j1) * ((j : ℝ) - j2))
      = ∑ j ∈ range (K + 1), d j * (j : ℝ) ^ 2 - (j1 + j2) * ∑ j ∈ range (K + 1), d j * j
        + j1 * j2 * ∑ j ∈ range (K + 1), d j := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro j _; ring
  rw [expand, hd0, hd1] at hsum
  have : ∑ j ∈ range (K + 1), d j * (j : ℝ) ^ 2
      = (∑ j ∈ range (K + 1), p j * (j : ℝ) ^ 2) * Q - (∑ j ∈ range (K + 1), q j * (j : ℝ) ^ 2) *
          P := by
    simp only [hd, sub_mul, sum_sub_distrib, sum_mul]
    congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring
  linarith

end HLUnimodal
