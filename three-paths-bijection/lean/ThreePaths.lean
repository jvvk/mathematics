import Mathlib

namespace ThreePaths

/-- First index of the minimum of `H` on `0..N`. -/
def IsFirstMin (H : ℕ → ℤ) (N k : ℕ) : Prop :=
  k ≤ N ∧ (∀ j ≤ N, H k ≤ H j) ∧ ∀ j < k, H k < H j

/-- Height after `k` steps reading from `r`, with wrap-around (`H 0 = 0`). -/
def R (H : ℕ → ℤ) (N r k : ℕ) : ℤ :=
  if r + k ≤ N then H (r + k) - H r else H (r + k - N) + H N - H r

/-- Rotated condition: first step is `-1`, all later heights `≥ -1`. -/
def Good (H : ℕ → ℤ) (N r : ℕ) : Prop :=
  r < N ∧ R H N r 1 = -1 ∧ ∀ k, 1 ≤ k → k ≤ N → -1 ≤ R H N r k

theorem good_iff (H : ℕ → ℤ) (N : ℕ) (h0 : H 0 = 0) (hN : H N = -1)
    (hs : ∀ i, i < N → H i - 1 ≤ H (i + 1)) (r : ℕ) (hr : r < N) :
    Good H N r ↔ IsFirstMin H N (r + 1) := by
  constructor
  · rintro ⟨_, h1, hk⟩
    have e1 : H (r + 1) = H r - 1 := by
      simp only [R] at h1
      rw [ite_eq_left (by omega)] at h1
      linarith
    have ge : ∀ j, r + 1 ≤ j → j ≤ N → H (r + 1) ≤ H j := by
      intro j h1' h2
      have := hk (j - r) (by omega) (by omega)
      simp only [R] at this
      rw [ite_eq_left (by omega)] at this
      have e : r + (j - r) = j := by omega
      rw [e] at this
      linarith
    have lt : ∀ j, 1 ≤ j → j ≤ r → H (r + 1) < H j := by
      intro j h1' h2
      have := hk (N - r + j) (by omega) (by omega)
      simp only [R] at this
      rw [ite_eq_right (by omega)] at this
      have e : r + (N - r + j) - N = j := by omega
      rw [e] at this
      linarith
    have hN' := ge N (by omega) le_rfl
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      by_cases c : r + 1 ≤ j
      · exact ge j c hj
      · by_cases j0 : j = 0
        · subst j0; linarith
        · exact (lt j (by omega) (by omega)).le
    · intro j hj
      by_cases j0 : j = 0
      · subst j0; linarith
      · exact lt j (by omega) (by omega)
  · rintro ⟨hle, hmin, hlt⟩
    have step : H (r + 1) < H r := hlt r (by omega)
    have e1 : H (r + 1) = H r - 1 := by
      have := hs r hr
      omega
    refine ⟨hr, ?_, ?_⟩
    · simp only [R]
      rw [ite_eq_left (by omega)]
      linarith
    · intro k hk1 hk2
      simp only [R]
      split_ifs with c
      · have := hmin (r + k) c
        linarith
      · have e : r + k - N < r + 1 := by omega
        have := hlt _ e
        linarith

theorem firstMin_unique (H : ℕ → ℤ) (N k k' : ℕ)
    (h : IsFirstMin H N k) (h' : IsFirstMin H N k') : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with c | c
  · have a := h'.2.2 k c
    have b := h.2.1 k' h'.1
    omega
  · have a := h.2.2 k' c
    have b := h'.2.1 k h.1
    omega

/-- Cycle lemma: a first minimum exists; `r = k-1` is good and is the only good position. -/
theorem cycle_lemma (H : ℕ → ℤ) (N : ℕ) (h0 : H 0 = 0) (hN : H N = -1)
    (hs : ∀ i, i < N → H i - 1 ≤ H (i + 1)) :
    ∃ k, IsFirstMin H N k ∧ Good H N (k - 1) ∧ ∀ r, Good H N r → r = k - 1 := by
  classical
  obtain ⟨m, hm, hmin⟩ :=
    Finset.exists_min_image (Finset.range (N + 1)) H ⟨0, by simp⟩
  have ex : ∃ k, k ≤ N ∧ H k = H m :=
    ⟨m, by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm, rfl⟩
  have fm : IsFirstMin H N (Nat.find ex) := by
    refine ⟨(Nat.find_spec ex).1, ?_, ?_⟩
    · intro j hj
      rw [(Nat.find_spec ex).2]
      exact hmin j (Finset.mem_range.2 (by omega))
    · intro j hj
      have hjN : j ≤ N := by
        have := (Nat.find_spec ex).1
        omega
      have h1 := hmin j (Finset.mem_range.2 (by omega))
      have hne : H j ≠ H m := fun e => Nat.find_min ex hj ⟨hjN, e⟩
      rw [(Nat.find_spec ex).2]
      omega
  refine ⟨Nat.find ex, fm, ?_, ?_⟩
  · have hpos : 1 ≤ Nat.find ex := by
      by_contra hc
      have h00 : Nat.find ex = 0 := by omega
      have := fm.2.1 N le_rfl
      rw [h00, h0, hN] at this
      omega
    have hle := fm.1
    exact (good_iff H N h0 hN hs (Nat.find ex - 1) (by omega)).2
      (by rwa [Nat.sub_add_cancel hpos])
  · intro r hr
    have := (good_iff H N h0 hN hs r hr.1).1 hr
    have := firstMin_unique H N _ _ fm this
    omega

#print axioms cycle_lemma

end ThreePaths
