import LeanProofs.Averaging373175.Chip
import LeanProofs.Averaging373175.MinConstr

/-!
# MO 373175: the matching construction for U (PROOF.md §2)

`τ = n·δ_c` (`n = 2m+1`, `c = m+1`) or `τ = m·δ_m + m·δ_{m+1}` (`n = 2m`). The candidate odometer
`v(x) = T(m - d(x))`, `T(j) = j(j+1)/2`, is written uniformly as `vf n`: `T(x-1)` left of the
centre, `T(n-x)` right of it, `0` outside `[0, n+1]` (`vf_odd_eq_paper`, `vf_even_eq_paper` match
the paper's formulas). The second-difference identity `τ + Δv = 1_[1,n]` (`identity_odd`,
`identity_even`) feeds `reach_M0_of_odometer`: the stabilisation of `τ` is `{1..n}` with
odometer `v`.
Reversed, this is an averaging sequence from `{1..n}` to `τ` using only moves with `|a - b| = 2`,
each lowering `Ψ` by exactly 8, so its length is `(Ψ({1..n}) - Ψ(τ))/8 = U(n)`.
-/

namespace Averaging373175

open Finset

/-- Triangular numbers `T(j) = j(j+1)/2` (integer valued; `T(-1) = T(0) = 0`). -/
def tri (j : ℤ) : ℤ := j * (j + 1) / 2

lemma two_mul_tri (j : ℤ) : 2 * tri j = j * (j + 1) := by
  unfold tri
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self j
  rw [hr]; omega

lemma tri_eq_zero {j : ℤ} (h : j = -1 ∨ j = 0) : tri j = 0 := by
  rcases h with rfl | rfl <;> rfl

lemma tri_nonneg {j : ℤ} (h : -1 ≤ j) : 0 ≤ tri j := by
  have := two_mul_tri j
  rcases (show j = -1 ∨ 0 ≤ j by omega) with rfl | h0
  · rfl
  · nlinarith

/-- The candidate odometer of PROOF.md §2, both parities at once. -/
def vf (n : ℕ) (x : ℤ) : ℤ :=
  if x < 0 then 0 else if 2 * x ≤ n + 1 then tri (x - 1) else if x ≤ n + 1 then tri (n - x) else 0

lemma vf_L {n : ℕ} {x j : ℤ} (h0 : 0 ≤ x) (h : 2 * x ≤ n + 1) (hj : j = x - 1) :
    vf n x = tri j := by
  subst hj; unfold vf; split_ifs <;> omega

lemma vf_R {n : ℕ} {x j : ℤ} (h : (n : ℤ) + 1 ≤ 2 * x) (h' : x ≤ n + 1) (hj : j = n - x) :
    vf n x = tri j := by
  subst hj; unfold vf; split_ifs
  · omega
  · congr 1; omega
  · rfl

/-- PROOF.md §2: `v = 0` off `[2, n-1]` (in particular `v(1) = v(n) = 0`). -/
lemma vf_zero {n : ℕ} {x : ℤ} (h : x ≤ 1 ∨ (n : ℤ) ≤ x) : vf n x = 0 := by
  unfold vf; split_ifs
  · rfl
  · exact tri_eq_zero (by omega)
  · exact tri_eq_zero (by omega)
  · rfl

lemma vf_nonneg (n : ℕ) (x : ℤ) : 0 ≤ vf n x := by
  unfold vf; split_ifs
  · exact le_rfl
  · exact tri_nonneg (by omega)
  · exact tri_nonneg (by omega)
  · exact le_rfl

/-- PROOF.md §2, `n = 2m+1`: `v(x) = T(m - d)` for `d = |x - c| ≤ m`, else 0. -/
theorem vf_odd_eq_paper (m : ℕ) (x : ℤ) :
    vf (2 * m + 1) x =
      if |x - (m + 1)| ≤ m then tri (m - |x - (m + 1)|) else 0 := by
  rcases le_total x (m + 1) with h | h
  · rw [abs_of_nonpos (by omega)]
    by_cases hx : 1 ≤ x
    · simp only [show -(x - (m + 1)) ≤ (m : ℤ) by omega, ↓reduceIte]
      rw [vf_L (j := x - 1) (by omega) (by push_cast; omega) rfl]; congr 1; ring
    · simp only [show ¬ -(x - (m + 1)) ≤ (m : ℤ) by omega, ↓reduceIte]
      rw [vf_zero (by omega)]
  · rw [abs_of_nonneg (by omega)]
    by_cases hx : x ≤ 2 * m + 1
    · simp only [show x - (m + 1) ≤ (m : ℤ) by omega, ↓reduceIte]
      rw [vf_R (j := ((2 * m + 1 : ℕ) : ℤ) - x) (by push_cast; omega) (by push_cast; omega) rfl]
      congr 1; push_cast; ring
    · simp only [show ¬ x - (m + 1) ≤ (m : ℤ) by omega, ↓reduceIte]
      rw [vf_zero (by push_cast; omega)]

/-- PROOF.md §2, `n = 2m`: `d(x) = x - m` for `x > m`, `m + 1 - x` for `x ≤ m`;
`v(x) = T(m - d)` for `d ≤ m`, else 0. -/
theorem vf_even_eq_paper (m : ℕ) (x : ℤ) :
    vf (2 * m) x =
      let d := if (m : ℤ) < x then x - m else m + 1 - x
      if d ≤ m then tri (m - d) else 0 := by
  simp only
  split_ifs with h1 h2 h2
  · rw [vf_R (j := ((2 * m : ℕ) : ℤ) - x) (by push_cast; omega) (by push_cast; omega) rfl]
    congr 1; push_cast; ring
  · rw [vf_zero (by push_cast; omega)]
  · rw [vf_L (j := x - 1) (by omega) (by push_cast; omega) rfl]; congr 1; ring
  · rw [vf_zero (by omega)]

/-- The pile `τ = n·δ_c` for `n = 2m+1`. -/
def tauOdd (m : ℕ) : Multiset ℤ := Multiset.replicate (2 * m + 1) ((m : ℤ) + 1)

/-- The piles `τ = m·δ_m + m·δ_{m+1}` for `n = 2m`. -/
def tauEven (m : ℕ) : Multiset ℤ :=
  Multiset.replicate m (m : ℤ) + Multiset.replicate m ((m : ℤ) + 1)

lemma count_tauOdd (m : ℕ) (y : ℤ) :
    ((tauOdd m).count y : ℤ) = if y = (m : ℤ) + 1 then 2 * m + 1 else 0 := by
  unfold tauOdd
  rw [Multiset.count_replicate]
  split_ifs <;> push_cast <;> omega

lemma count_tauEven (m : ℕ) (y : ℤ) :
    ((tauEven m).count y : ℤ) = (if y = m then m else 0) + (if y = (m : ℤ) + 1 then m else 0) := by
  unfold tauEven
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  split_ifs <;> push_cast <;> omega

/-- **Second-difference identity, `n = 2m+1` (PROOF.md §2).** `τ + Δv = 1_[1,n]`: away from the
pile the second difference of `T` is 1 inside `[1, n]` and 0 outside; at the pile `Δv = 1 - n`. -/
theorem identity_odd (m : ℕ) (y : ℤ) :
    ((tauOdd m).count y : ℤ) + lap (vf (2 * m + 1)) y =
      if 1 ≤ y ∧ y ≤ ((2 * m + 1 : ℕ) : ℤ) then 1 else 0 := by
  rw [count_tauOdd]
  unfold lap
  push_cast
  by_cases hout : y ≤ 0 ∨ 2 * (m : ℤ) + 2 ≤ y
  · -- outside `[1, n]`: all three values of `v` vanish
    rw [vf_zero (by push_cast; omega), vf_zero (by push_cast; omega), vf_zero (by push_cast; omega)]
    split_ifs <;> omega
  by_cases hc : y = (m : ℤ) + 1
  · -- the pile: `n + 2T(m-1) - 2T(m) = 1`
    subst hc
    rw [vf_L (j := (m : ℤ) - 1) (by omega) (by push_cast; omega) (by omega),
      vf_R (j := (m : ℤ) - 1) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega),
      vf_L (j := (m : ℤ)) (by omega) (by push_cast; omega) (by omega)]
    split_ifs <;> first | omega | linarith [two_mul_tri ((m : ℤ) - 1), two_mul_tri (m : ℤ)]
  rcases (show y ≤ m ∨ (m : ℤ) + 2 ≤ y by omega) with hl | hr
  · -- left of the pile: `T(y-2) + T(y) - 2T(y-1) = 1`
    rw [vf_L (j := y - 2) (by omega) (by push_cast; omega) (by omega),
      vf_L (j := y) (by omega) (by push_cast; omega) (by omega),
      vf_L (j := y - 1) (by omega) (by push_cast; omega) (by omega)]
    split_ifs <;> first | omega |
      linarith [two_mul_tri (y - 2), two_mul_tri (y - 1), two_mul_tri y]
  · -- right of the pile, symmetric
    rw [vf_R (j := 2 * m + 2 - y) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega),
      vf_R (j := 2 * m - y) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega),
      vf_R (j := 2 * m + 1 - y) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)]
    split_ifs <;> first | omega |
      linarith [two_mul_tri (2 * m + 2 - y), two_mul_tri (2 * m - y), two_mul_tri (2 * m + 1 - y)]

/-- **Second-difference identity, `n = 2m` (PROOF.md §2).** `τ + Δv = 1_[1,n]`; at each pile site
`Δv = 1 - m`. -/
theorem identity_even (m : ℕ) (y : ℤ) :
    ((tauEven m).count y : ℤ) + lap (vf (2 * m)) y =
      if 1 ≤ y ∧ y ≤ ((2 * m : ℕ) : ℤ) then 1 else 0 := by
  rw [count_tauEven]
  unfold lap
  push_cast
  by_cases hout : y ≤ 0 ∨ 2 * (m : ℤ) + 1 ≤ y
  · -- outside `[1, n]` (for `m = 0` the empty piles sit at 0 and 1)
    rw [vf_zero (by push_cast; omega), vf_zero (by push_cast; omega), vf_zero (by push_cast; omega)]
    split_ifs <;> omega
  by_cases hc1 : y = (m : ℤ)
  · -- left pile: `m + T(m-2) - T(m-1) = 1`
    subst hc1
    rw [vf_L (j := (m : ℤ) - 2) (by omega) (by push_cast; omega) (by omega),
      vf_R (j := (m : ℤ) - 1) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega),
      vf_L (j := (m : ℤ) - 1) (by omega) (by push_cast; omega) (by omega)]
    split_ifs <;> first | omega | linarith [two_mul_tri ((m : ℤ) - 2), two_mul_tri ((m : ℤ) - 1)]
  by_cases hc2 : y = (m : ℤ) + 1
  · -- right pile: `m + T(m-1) + T(m-2) - 2T(m-1) = 1`
    subst hc2
    rw [vf_L (j := (m : ℤ) - 1) (by omega) (by push_cast; omega) (by omega),
      vf_R (j := (m : ℤ) - 2) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega),
      vf_R (j := (m : ℤ) - 1) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)]
    split_ifs <;> first | omega | linarith [two_mul_tri ((m : ℤ) - 2), two_mul_tri ((m : ℤ) - 1)]
  rcases (show y ≤ (m : ℤ) - 1 ∨ (m : ℤ) + 2 ≤ y by omega) with hl | hr
  · rw [vf_L (j := y - 2) (by omega) (by push_cast; omega) (by omega),
      vf_L (j := y) (by omega) (by push_cast; omega) (by omega),
      vf_L (j := y - 1) (by omega) (by push_cast; omega) (by omega)]
    split_ifs <;> first | omega |
      linarith [two_mul_tri (y - 2), two_mul_tri (y - 1), two_mul_tri y]
  · rw [vf_R (j := 2 * m + 1 - y) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega),
      vf_R (j := 2 * m - 1 - y) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega),
      vf_R (j := 2 * m - y) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)]
    split_ifs <;> first | omega |
      linarith [two_mul_tri (2 * m + 1 - y), two_mul_tri (2 * m - 1 - y), two_mul_tri (2 * m - y)]

/-- PROOF.md §2: `Φ(τ) = 0` for `n = 2m+1`. -/
lemma psi_tauOdd (m : ℕ) : Psi (((2 * m + 1 : ℕ) : ℤ) + 1) (tauOdd m) = 0 := by
  simp [Psi, tauOdd, Multiset.map_replicate, Multiset.sum_replicate]
  ring

/-- PROOF.md §2: `Φ(τ) = n/4` for `n = 2m`, i.e. `Ψ(τ) = n`. -/
lemma psi_tauEven (m : ℕ) : Psi (((2 * m : ℕ) : ℤ) + 1) (tauEven m) = 2 * m := by
  simp [Psi, tauEven, Multiset.map_replicate, Multiset.sum_replicate]
  ring

/-- **Max attainment, `n = 2m+1` (PROOF.md §2).** The reverse of the stabilisation of
`τ = n·δ_c` is a complete averaging sequence of `U(n)` moves. Its length also equals `Σ v`. -/
theorem max_odd (m : ℕ) :
    ∃ k, Reach k (M0 (2 * m + 1)) (tauOdd m) ∧ Terminal (tauOdd m) ∧
      24 * (k : ℤ) = ((2 * m + 1 : ℕ) : ℤ) ^ 3 - (2 * m + 1 : ℕ) ∧
      (k : ℤ) = ∑ y ∈ Icc 0 ((2 * m + 1 : ℕ) : ℤ), vf (2 * m + 1) y := by
  obtain ⟨k, u, hR, -, -, hk⟩ := reach_M0_of_odometer (2 * m + 1) (tauOdd m) (vf (2 * m + 1))
    (vf_nonneg _) (fun y h => vf_zero h) (identity_odd m)
  refine ⟨k, hR.reverse, ?_, ?_, hk⟩
  · apply terminal_of_two (p := (m : ℤ) + 1) (q := (m : ℤ) + 1) (Or.inl rfl)
    intro x hx
    exact Or.inl (Multiset.eq_of_mem_replicate hx)
  · have h1 := hR.psi (s := ((2 * m + 1 : ℕ) : ℤ) + 1)
    rw [psi_tauOdd] at h1
    have h3 := three_psi_M0 (2 * m + 1)
    linarith

/-- **Max attainment, `n = 2m` (PROOF.md §2).** The reverse of the stabilisation of
`τ = m·δ_m + m·δ_{m+1}` is a complete averaging sequence of `U(n)` moves. -/
theorem max_even (m : ℕ) :
    ∃ k, Reach k (M0 (2 * m)) (tauEven m) ∧ Terminal (tauEven m) ∧
      24 * (k : ℤ) = ((2 * m : ℕ) : ℤ) ^ 3 - 4 * (2 * m : ℕ) ∧
      (k : ℤ) = ∑ y ∈ Icc 0 ((2 * m : ℕ) : ℤ), vf (2 * m) y := by
  obtain ⟨k, u, hR, -, -, hk⟩ := reach_M0_of_odometer (2 * m) (tauEven m) (vf (2 * m))
    (vf_nonneg _) (fun y h => vf_zero h) (identity_even m)
  refine ⟨k, hR.reverse, ?_, ?_, hk⟩
  · apply terminal_of_two (p := (m : ℤ)) (q := (m : ℤ) + 1) (Or.inr (by omega))
    intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
  · have h1 := hR.psi (s := ((2 * m : ℕ) : ℤ) + 1)
    rw [psi_tauEven] at h1
    have h3 := three_psi_M0 (2 * m)
    push_cast at h1 h3 ⊢
    linarith

lemma U_eq_of_odd {n k : ℕ} (hn : n % 2 = 1) (h : 24 * (k : ℤ) = (n : ℤ) ^ 3 - n) : U n = k := by
  have hn3 : n ≤ n ^ 3 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hc : ((n ^ 3 - n : ℕ) : ℤ) = (n : ℤ) ^ 3 - n := by push_cast [Nat.cast_sub hn3]; ring
  unfold U
  simp only [hn, ↓reduceIte]
  omega

lemma U_eq_of_even {n k : ℕ} (hn : n % 2 = 0) (h : 24 * (k : ℤ) = (n : ℤ) ^ 3 - 4 * n) :
    U n = k := by
  unfold U
  simp only [show ¬ n % 2 = 1 by omega, ↓reduceIte]
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n
    · simp at h ⊢; omega
    · omega
  · have h4 : 4 * n ≤ n ^ 3 := by
      calc 4 * n ≤ n * n * n := by
            have : 4 ≤ n * n := by nlinarith
            nlinarith
        _ = n ^ 3 := by ring
    have hc : ((n ^ 3 - 4 * n : ℕ) : ℤ) = (n : ℤ) ^ 3 - 4 * n := by
      push_cast [Nat.cast_sub h4]; ring
    omega

/-- **Max attainment (PROOF.md §2).** For every `n` there is a complete sequence of exactly `U(n)`
moves from `{1, ..., n}`. -/
theorem max_attained (n : ℕ) : ∃ M, Reach (U n) (M0 n) M ∧ Terminal M := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 1 ∨ n = 2 * m := ⟨n / 2, by omega⟩
  · obtain ⟨k, hR, ht, hk, -⟩ := max_odd m
    rw [U_eq_of_odd (by omega) hk]
    exact ⟨_, hR, ht⟩
  · obtain ⟨k, hR, ht, hk, -⟩ := max_even m
    rw [U_eq_of_even (by omega) hk]
    exact ⟨_, hR, ht⟩

/-- PROOF.md §2, "Summing": `Σ v = U(n)` (here obtained as the number of firings, which is both
`Σ v` and, by the `Ψ` count, `U(n)`). -/
theorem sum_vf (n : ℕ) : ∑ y ∈ Icc 0 (n : ℤ), vf n y = U n := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 1 ∨ n = 2 * m := ⟨n / 2, by omega⟩
  · obtain ⟨k, -, -, hk, hs⟩ := max_odd m
    rw [U_eq_of_odd (by omega) hk, hs]
  · obtain ⟨k, -, -, hk, hs⟩ := max_even m
    rw [U_eq_of_even (by omega) hk, hs]

end Averaging373175
