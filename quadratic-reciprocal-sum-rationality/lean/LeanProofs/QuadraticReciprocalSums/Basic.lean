import Mathlib

/-!
# Quadratic reciprocal sums (MathOverflow 498167): series basics and the telescoping case

For integers `a, b, c` the question asks when `S = ∑_{n ≥ 0} 1 / (a n ^ 2 + b n + c)` is rational.
With `x = b / (2a)` and `d ^ 2 = D / (4 a ^ 2)`, `D = b ^ 2 - 4ac`, the summand is
`(1 / a) / ((n + x) ^ 2 - d ^ 2)`, so everything reduces to

  `F d u = ∑_{n ≥ 0} 1 / ((n + u) ^ 2 - d ^ 2)`.

This file proves: summability (unconditionally; a zero denominator is a zero term in Lean), the shift
`F d u = ∑_{j < m} (...) + F d (u + m)`, rationality of the shift corrections when `u` and `d ^ 2` are rational,
and target 1: when `D = k ^ 2 a ^ 2` with `k ≥ 1` the series telescopes to an explicit rational.
-/

open Complex Finset Filter Topology

namespace QuadraticReciprocalSums

/-- `F d u = ∑_{n ≥ 0} 1 / ((n + u) ^ 2 - d ^ 2)`. -/
noncomputable def F (d u : ℂ) : ℂ := ∑' n : ℕ, 1 / (((n : ℂ) + u) ^ 2 - d ^ 2)

/-- `∑ 1 / ((n + p) (n + q))` converges for all complex `p, q` (terms are eventually `≤ 4 / n ^ 2`). -/
lemma summable_inv_mul (p q : ℂ) :
    Summable fun n : ℕ => 1 / (((n : ℂ) + p) * ((n : ℂ) + q)) := by
  have hg : Summable fun n : ℕ => (4 : ℝ) * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 4
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop (⌈2 * (‖p‖ + ‖q‖)⌉₊ + 1)] with n hn
  have hn' : 2 * (‖p‖ + ‖q‖) + 1 ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * (‖p‖ + ‖q‖))
    have h2 : ((⌈2 * (‖p‖ + ‖q‖)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hp0 := norm_nonneg p
  have hq0 := norm_nonneg q
  have hnorm : ∀ r : ℂ, ‖r‖ ≤ ‖p‖ + ‖q‖ → (n : ℝ) / 2 ≤ ‖(n : ℂ) + r‖ := by
    intro r hr
    have h : ‖(n : ℂ)‖ ≤ ‖(n : ℂ) + r‖ + ‖r‖ := by
      calc ‖(n : ℂ)‖ = ‖((n : ℂ) + r) - r‖ := by ring_nf
        _ ≤ ‖(n : ℂ) + r‖ + ‖r‖ := norm_sub_le _ _
    rw [Complex.norm_natCast] at h
    linarith
  have h1 := hnorm p (by linarith)
  have h2 := hnorm q (by linarith)
  have hnpos : (0 : ℝ) < n / 2 := by linarith
  calc ‖1 / (((n : ℂ) + p) * ((n : ℂ) + q))‖
      = 1 / (‖(n : ℂ) + p‖ * ‖(n : ℂ) + q‖) := by rw [norm_div, norm_one, norm_mul]
    _ ≤ 1 / (((n : ℝ) / 2) * ((n : ℝ) / 2)) := by gcongr
    _ = 4 * (1 / (n : ℝ) ^ 2) := by field_simp; ring

lemma summable_F (d u : ℂ) : Summable fun n : ℕ => 1 / (((n : ℂ) + u) ^ 2 - d ^ 2) :=
  (summable_inv_mul (u - d) (u + d)).congr fun n => by ring_nf

/-- Shifting `u` by a natural number changes `F d u` by a finite sum. -/
lemma F_shift (d u : ℂ) (m : ℕ) :
    F d u = ∑ j ∈ range m, 1 / (((j : ℂ) + u) ^ 2 - d ^ 2) + F d (u + m) := by
  rw [F, F, ← (summable_F d u).sum_add_tsum_nat_add m]
  refine congrArg (fun t => _ + t) (tsum_congr fun n => ?_)
  push_cast
  ring_nf

/-- The shift corrections are rational when `u` and `d ^ 2` are. -/
lemma sum_rat (u r : ℚ) (d : ℂ) (hd : d ^ 2 = r) (m : ℕ) :
    ∃ q : ℚ, ∑ j ∈ range m, 1 / (((j : ℂ) + u) ^ 2 - d ^ 2) = (q : ℂ) :=
  ⟨∑ j ∈ range m, 1 / (((j : ℚ) + u) ^ 2 - r), by rw [hd]; push_cast; rfl⟩

/-- Shifting a rational `u` by an integer changes `F d u` by a rational number, when `d ^ 2` is rational. -/
lemma F_sub_shift_rat (u r : ℚ) (d : ℂ) (hd : d ^ 2 = r) (k : ℤ) :
    ∃ q : ℚ, F d u - F d (u + k) = q := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · obtain ⟨q, hq⟩ := sum_rat u r d hd m
    refine ⟨q, ?_⟩
    rw [F_shift d u m, ← hq]
    push_cast
    ring
  · obtain ⟨q, hq⟩ := sum_rat (u - m) r d hd m
    refine ⟨-q, ?_⟩
    have h := F_shift d ((u : ℂ) - m) m
    push_cast at hq h ⊢
    rw [sub_add_cancel, hq] at h
    rw [← sub_eq_add_neg, h]
    ring

/-! ### Target 1: the telescoping case `D = k ^ 2 a ^ 2` -/

/-- One partial-sum identity: `∑_{n < N} (f n - f (n + k)) = ∑_{j < k} f j - ∑_{j < k} f (N + j)`. -/
lemma sum_range_sub_shift (f : ℕ → ℝ) (k N : ℕ) :
    ∑ n ∈ range N, (f n - f (n + k)) = ∑ j ∈ range k, f j - ∑ j ∈ range k, f (N + j) := by
  have h1 := Finset.sum_range_add f k N
  have h2 := Finset.sum_range_add f N k
  rw [Finset.sum_sub_distrib]
  simp only [add_comm _ k] at h1 ⊢
  rw [add_comm N k] at h2
  have h3 : ∑ x ∈ range N, f (k + x) = ∑ x ∈ range N, f (x + k) :=
    Finset.sum_congr rfl fun x _ => by rw [add_comm]
  linarith

/-- A `k`-step telescoping series of a function tending to zero. -/
lemma hasSum_sub_shift (f : ℕ → ℝ) (k : ℕ) (hf : Tendsto f atTop (𝓝 0))
    (hs : Summable fun n => f n - f (n + k)) :
    HasSum (fun n => f n - f (n + k)) (∑ j ∈ range k, f j) := by
  rw [hs.hasSum_iff_tendsto_nat]
  simp_rw [sum_range_sub_shift]
  have : Tendsto (fun N => ∑ j ∈ range k, f (N + j)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range k) fun j (_ : j ∈ range k) =>
      hf.comp (tendsto_add_atTop_nat j)
    simpa using this
  simpa using tendsto_const_nhds.sub this

/-- The summand of the question. -/
noncomputable def term (a b c : ℤ) (n : ℕ) : ℝ := 1 / ((a : ℝ) * n ^ 2 + b * n + c)

/-- Completing the square: `a n ^ 2 + b n + c = a ((n + b / (2a)) ^ 2 - d ^ 2)` when `d ^ 2 = D / (4 a ^ 2)`. -/
lemma quad_eq (a b c : ℤ) (ha : a ≠ 0) (d : ℂ) (hd : d ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) / (4 * a ^ 2))
    (y : ℂ) : (a : ℂ) * y ^ 2 + b * y + c = a * ((y + b / (2 * a)) ^ 2 - d ^ 2) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [hd]
  push_cast
  field_simp
  ring

/-- The series as a complex number is `F d (b / (2a)) / a`. -/
lemma ofReal_tsum_term (a b c : ℤ) (ha : a ≠ 0) (d : ℂ)
    (hd : d ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) / (4 * a ^ 2)) :
    ((∑' n : ℕ, term a b c n : ℝ) : ℂ) = 1 / a * F d (b / (2 * a)) := by
  rw [Complex.ofReal_tsum, F, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [term]
  push_cast
  rw [quad_eq a b c ha d hd, one_div_mul_one_div]

lemma exists_d (a b c : ℤ) : ∃ d : ℂ, d ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) / (4 * a ^ 2) :=
  IsAlgClosed.exists_pow_nat_eq _ two_pos

lemma summable_term (a b c : ℤ) (ha : a ≠ 0) : Summable (term a b c) := by
  obtain ⟨d, hd⟩ := exists_d a b c
  rw [← Complex.summable_ofReal]
  refine ((summable_F d (b / (2 * a))).mul_left (1 / (a : ℂ))).congr fun n => ?_
  simp only [term]
  push_cast
  rw [quad_eq a b c ha d hd, one_div_mul_one_div]

/-- **Target 1 (explicit form).** If `D = b ^ 2 - 4ac = k ^ 2 a ^ 2` with `k ≥ 1`, then with the root
`r = (-b + k a) / (2a)` the series telescopes: `S = (1 / (a k)) ∑_{j < k} 1 / (j - r)`. -/
theorem telescoping_eq (a b c : ℤ) (ha : a ≠ 0) (hne : ∀ n : ℕ, a * (n : ℤ) ^ 2 + b * n + c ≠ 0)
    (k : ℕ) (hk : 0 < k) (hD : b ^ 2 - 4 * a * c = (k : ℤ) ^ 2 * a ^ 2) :
    ∑' n : ℕ, term a b c n =
      1 / (a * k) * ∑ j ∈ range k, 1 / ((j : ℝ) - (-b + k * a) / (2 * a)) := by
  set r : ℝ := (-b + k * a) / (2 * a) with hr
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hD' : (b : ℝ) ^ 2 - 4 * a * c = (k : ℝ) ^ 2 * a ^ 2 := by exact_mod_cast hD
  have hfac : ∀ y : ℝ, (a : ℝ) * y ^ 2 + b * y + c = a * (y - r) * (y + k - r) := by
    intro y
    have hc : (c : ℝ) = ((b : ℝ) ^ 2 - (k : ℝ) ^ 2 * a ^ 2) / (4 * a) := by
      field_simp; linarith
    rw [hr, hc]; field_simp; ring
  have hne' : ∀ n : ℕ, (a : ℝ) * (n : ℝ) ^ 2 + b * n + c ≠ 0 := fun n => by exact_mod_cast hne n
  set f : ℕ → ℝ := fun n => 1 / ((n : ℝ) - r) with hf
  have hterm : ∀ n, term a b c n = 1 / (a * k) * (f n - f (n + k)) := by
    intro n
    have h := hne' n
    rw [hfac] at h
    have h1 : (n : ℝ) - r ≠ 0 := fun h0 => h (by rw [h0]; ring)
    have h2 : (n : ℝ) + k - r ≠ 0 := fun h0 => h (by rw [h0]; ring)
    simp only [term, hf]
    rw [hfac]
    push_cast
    field_simp
    ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) - r) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact this.inv_tendsto_atTop.congr fun n => by simp [hf]
  have hs : Summable fun n => f n - f (n + k) := by
    refine ((summable_term a b c ha).mul_left ((a : ℝ) * k)).congr fun n => ?_
    simp only [hterm]
    field_simp
  have h := (hasSum_sub_shift f k hlim hs).mul_left (1 / ((a : ℝ) * k))
  rw [← (h.congr_fun hterm).tsum_eq]

/-- **Target 1.** If `D = k ^ 2 a ^ 2` for an integer `k ≥ 1`, the sum is rational. -/
theorem telescoping_rat (a b c : ℤ) (ha : a ≠ 0) (hne : ∀ n : ℕ, a * (n : ℤ) ^ 2 + b * n + c ≠ 0)
    (k : ℕ) (hk : 0 < k) (hD : b ^ 2 - 4 * a * c = (k : ℤ) ^ 2 * a ^ 2) :
    ∃ q : ℚ, ∑' n : ℕ, term a b c n = q :=
  ⟨1 / (a * k) * ∑ j ∈ range k, 1 / ((j : ℚ) - (-b + k * a) / (2 * a)), by
    rw [telescoping_eq a b c ha hne k hk hD]; push_cast; rfl⟩

end QuadraticReciprocalSums
