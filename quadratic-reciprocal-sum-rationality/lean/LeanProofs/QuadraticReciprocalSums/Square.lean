import LeanProofs.QuadraticReciprocalSums.Headlines

/-!
# Quadratic reciprocal sums: `D > 0` a square, not telescoping (target 7, from the ASST criterion)

Posted answer, section 1. Let `D = s ^ 2`, `s > 0`, with roots `α, β = (-b ± s) / (2a)`. Take `q = 2|a|`,
`σ = sign a`, `N = |b| + s + 1` and `s₁ = q N + σ (b - s)`, `s₂ = q N + σ (b + s)` (positive integers). For
`n = N + j`,

  `(q j + s₁)(q j + s₂) = 4a (a n ^ 2 + b n + c)`,

so `S = r + ∑_{j ≥ 0} 4a / ((q j + s₁)(q j + s₂))` with `r` rational. Here `s₂ - s₁ = 2σ s`, so
`s₁ ≡ s₂ (mod q)` exactly when `a ∣ s`, that is when `D = k ^ 2 a ^ 2`; outside that case the ASST criterion
makes the tail, hence `S`, transcendental.
-/

open Complex Finset Filter Topology Real

namespace QuadraticReciprocalSums

/-- The finite head of the series is rational. -/
lemma sum_term_rat (a b c : ℤ) (N : ℕ) : ∃ r : ℚ, ∑ i ∈ range N, term a b c i = (r : ℝ) :=
  ⟨∑ i ∈ range N, 1 / ((a : ℚ) * i ^ 2 + b * i + c), by simp only [term]; push_cast; rfl⟩

/-- **Target 7.** Given the ASST criterion, a positive square discriminant outside the telescoping case gives
a transcendental sum. -/
theorem headline_square (hA : ASSTStatement) (a b c : ℤ) (ha : a ≠ 0) (hD : 0 < b ^ 2 - 4 * a * c)
    (hsq : IsSquare (b ^ 2 - 4 * a * c))
    (hnt : ∀ k : ℕ, 0 < k → b ^ 2 - 4 * a * c ≠ (k : ℤ) ^ 2 * a ^ 2) :
    Transcendental ℚ (∑' n : ℕ, 1 / ((a : ℝ) * n ^ 2 + b * n + c)) := by
  obtain ⟨t, ht⟩ := hsq
  set s : ℕ := t.natAbs with hsdef
  have hs2 : b ^ 2 - 4 * a * c = (s : ℤ) ^ 2 := by rw [ht, hsdef, Int.natCast_natAbs, sq_abs, sq]
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at hs2; simp at hs2; omega
    · exact h
  set σ : ℤ := a.sign with hσ
  have hσa : σ * (a.natAbs : ℤ) = a := Int.sign_mul_natAbs a
  have hσσ : σ * σ = 1 := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [hσ, Int.sign_eq_neg_one_of_neg h]; norm_num
    · rw [hσ, Int.sign_eq_one_of_pos h]; norm_num
  have hσabs : |σ| = 1 := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [hσ, Int.sign_eq_neg_one_of_neg h]; norm_num
    · rw [hσ, Int.sign_eq_one_of_pos h]; norm_num
  set q : ℕ := 2 * a.natAbs with hq
  set N : ℕ := b.natAbs + s + 1 with hN
  have hqpos : 0 < q := by have := Int.natAbs_pos.mpr ha; omega
  set s₁ : ℤ := q * N + σ * (b - s) with hs₁
  set s₂ : ℤ := q * N + σ * (b + s) with hs₂
  -- positivity of `s₁, s₂`
  have hqN : (2 : ℤ) * N ≤ q * N := by
    have : (2 : ℤ) ≤ q := by
      have := Int.natAbs_pos.mpr ha
      have : (2 : ℕ) ≤ q := by omega
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hbnd : ∀ y : ℤ, |y| ≤ |b| + s → 0 < q * N + σ * y := by
    intro y hy
    have h1 : |σ * y| ≤ |b| + s := by rw [abs_mul, hσabs, one_mul]; exact hy
    have h2 := neg_abs_le (σ * y)
    have h3 : (N : ℤ) = |b| + s + 1 := by rw [hN]; push_cast; rw [Int.natCast_natAbs]
    linarith
  have hs₁pos : 0 < s₁ := hbnd _ (by
    have := abs_sub (b) (s : ℤ); rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ s)] at this; exact this)
  have hs₂pos : 0 < s₂ := hbnd _ (by
    have := abs_add_le (b) (s : ℤ); rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ s)] at this; exact this)
  -- the key identity
  have hkey : ∀ j : ℕ, ((q : ℤ) * j + s₁) * ((q : ℤ) * j + s₂) =
      4 * a * (a * ((N + j : ℕ) : ℤ) ^ 2 + b * ((N + j : ℕ) : ℤ) + c) := by
    intro j
    have hqa : (q : ℤ) = 2 * (a.natAbs : ℤ) := by rw [hq, Nat.cast_mul, Nat.cast_ofNat]
    have e2 : (q : ℤ) * σ = 2 * a := by rw [hqa]; linear_combination 2 * hσa
    have e3 : ((q : ℤ)) ^ 2 = 4 * a ^ 2 := by
      rw [hqa, mul_pow, Int.natAbs_sq]; ring
    push_cast
    rw [hs₁, hs₂]
    linear_combination ((N : ℤ) + j) ^ 2 * e3 + 2 * b * ((N : ℤ) + j) * e2 +
      (b ^ 2 - (s : ℤ) ^ 2) * hσσ + hs2
  -- not congruent
  have hncong : ¬ s₁.toNat ≡ s₂.toNat [MOD q] := by
    rw [Nat.modEq_iff_dvd, Int.toNat_of_nonneg hs₁pos.le, Int.toNat_of_nonneg hs₂pos.le]
    intro hdvd
    have hdiff : s₂ - s₁ = (2 : ℤ) * (σ * s) := by rw [hs₁, hs₂]; ring
    rw [hdiff, hq] at hdvd
    push_cast at hdvd
    have h1 : |a| ∣ σ * s := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
    have h2 : a ∣ σ * s := (abs_dvd _ _).mp h1
    have h3 : a ∣ (s : ℤ) := by
      have := dvd_mul_of_dvd_right h2 σ
      rwa [← mul_assoc, hσσ, one_mul] at this
    obtain ⟨u, hu⟩ := h3
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; omega
    apply hnt u.natAbs (Int.natAbs_pos.mpr hu0)
    rw [hs2, hu, Int.natAbs_sq]; ring
  have hne : s₁.toNat ≠ s₂.toNat := by
    intro h
    apply hncong
    rw [h]
  have hA4 : (4 * a : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num) ha
  have htail := (hA q s₁.toNat s₂.toNat hqpos (by omega) (by omega) hne (4 * a) hA4).mpr hncong
  -- split the series
  have hsplit := (summable_term a b c ha).sum_add_tsum_nat_add N
  have htailEq : ∑' j : ℕ, term a b c (j + N) =
      ∑' j : ℕ, ((4 * a : ℚ) : ℝ) / (((q : ℝ) * j + (s₁.toNat : ℕ)) * ((q : ℝ) * j + (s₂.toNat : ℕ))) := by
    refine tsum_congr fun j => ?_
    have hk : (((q : ℤ) * j + s₁) * ((q : ℤ) * j + s₂) : ℤ) =
        4 * a * (a * ((N + j : ℕ) : ℤ) ^ 2 + b * ((N + j : ℕ) : ℤ) + c) := hkey j
    have hkR : ((q : ℝ) * j + (s₁.toNat : ℕ)) * ((q : ℝ) * j + (s₂.toNat : ℕ)) =
        4 * a * (a * ((N + j : ℕ) : ℝ) ^ 2 + b * ((N + j : ℕ) : ℝ) + c) := by
      have e1 : ((s₁.toNat : ℕ) : ℝ) = (s₁ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hs₁pos.le
      have e2 : ((s₂.toNat : ℕ) : ℝ) = (s₂ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hs₂pos.le
      rw [e1, e2]
      exact_mod_cast hk
    rw [hkR]
    simp only [term]
    have ha4 : (4 * a : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num) ha
    push_cast
    rw [div_mul_cancel_left₀ ha4, one_div]
    ring_nf
  obtain ⟨r, hr⟩ := sum_term_rat a b c N
  intro halg
  apply htail
  have hval : ∑' j : ℕ, ((4 * a : ℚ) : ℝ) / (((q : ℝ) * j + (s₁.toNat : ℕ)) *
      ((q : ℝ) * j + (s₂.toNat : ℕ))) = (∑' n : ℕ, term a b c n) - r := by
    rw [← htailEq, ← hsplit, hr]; ring
  rw [hval]
  exact halg.sub (isAlgebraic_ratCast ℚ r)

end QuadraticReciprocalSums
