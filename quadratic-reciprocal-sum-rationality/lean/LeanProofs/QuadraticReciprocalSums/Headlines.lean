import LeanProofs.QuadraticReciprocalSums.Independence

/-!
# Quadratic reciprocal sums: the three transcendence headlines (targets 4, 5, 6)

For integers `a ≠ 0`, `b`, `c` with `a ∣ b`, write `D = b ^ 2 - 4ac`, `x = b / (2a) ∈ ½ℤ` and
`S = ∑_{n ≥ 0} 1 / (a n ^ 2 + b n + c)`.

* (A) `D > 0` not a square: `S` is transcendental, given Schanuel.
* (B) `D < 0`: `S` is transcendental, given Nesterenko's Corollary 6.
* (C) `D = 0`: `S` is transcendental, given Lindemann.

For (A) and (B): `S = F d x / a`, and since `2x ∈ ℤ` the two halves `F d x`, `F d (1 - x)` differ by a rational,
so `2 a S = B d x + q`, and `B d x` is transcendental (Independence.lean). For (C): `S = (q + c π ^ 2) / a` with
`c = 1/6` or `1/2`, by `hasSum_zeta_two`.

In (A) and (B) no denominator vanishes (the roots are irrational or non-real), so no hypothesis is needed.
In (C) the question's hypothesis that no denominator vanishes is also not needed in Lean: a zero denominator
is a zero term, which changes the sum by a rational number only.
-/

open Complex Finset Filter Topology Real

namespace QuadraticReciprocalSums

lemma isAlgebraic_rat (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := isAlgebraic_ratCast ℚ q

lemma transcendental_of_ofReal {x : ℝ} (h : Transcendental ℚ (x : ℂ)) : Transcendental ℚ x :=
  (transcendental_algebraMap_iff (A := ℂ) (algebraMap ℝ ℂ).injective).mp h

/-- A square root of a rational non-square is not rational. -/
lemma not_rat_of_sq (r : ℚ) (d : ℂ) (hd : d ^ 2 = r) (hr : ¬ IsSquare r) : ∀ q : ℚ, d ≠ q := by
  rintro q rfl
  exact hr ⟨q, by exact_mod_cast (by rw [← hd]; ring : (r : ℂ) = q * q)⟩

/-- **The common reduction for (A) and (B).** If `a ∣ b`, `d ^ 2 = D / (4 a ^ 2)` is not a rational square and
`B d (b / (2a))` is transcendental, then so is `S`. -/
theorem transcendental_of_B (a b c : ℤ) (ha : a ≠ 0) (hab : a ∣ b) (d : ℂ)
    (hd : d ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) / (4 * a ^ 2))
    (hsq : ¬ IsSquare (((b ^ 2 - 4 * a * c : ℤ) : ℚ) / (4 * a ^ 2)))
    (hB : Transcendental ℚ (B d (((b : ℚ) / (2 * a) : ℚ) : ℂ))) :
    Transcendental ℚ (∑' n : ℕ, term a b c n) := by
  obtain ⟨e, rfl⟩ := hab
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  set x : ℚ := ((a * e : ℤ) : ℚ) / (2 * a) with hx
  set r : ℚ := (((a * e) ^ 2 - 4 * a * c : ℤ) : ℚ) / (4 * a ^ 2) with hr
  have hd' : d ^ 2 = (r : ℂ) := by rw [hd, hr]; push_cast; ring
  have hxe : (x : ℂ) = e / 2 := by rw [hx]; push_cast; field_simp
  have hx2 : (x : ℂ) + ((1 - e : ℤ) : ℂ) = 1 - x := by rw [hxe]; push_cast; ring
  obtain ⟨q, hq⟩ := F_sub_shift_rat x r d hd' (1 - e)
  rw [hx2] at hq
  have hbil := bilateral_rat x r d hd' hsq
  have hS := ofReal_tsum_term a (a * e) c ha d hd
  have hxb : ((a * e : ℤ) : ℂ) / (2 * a) = x := by rw [hx]; push_cast; ring
  rw [hxb] at hS
  apply transcendental_of_ofReal
  intro hSalg
  apply hB
  have hval : B d x = ((2 * a : ℤ) : ℂ) * ((∑' n : ℕ, term a (a * e) c n : ℝ) : ℂ) - q := by
    rw [hS, ← hbil]
    push_cast
    rw [show (2 * (a : ℂ)) * (1 / a * F d x) = 2 * F d x by field_simp]
    linear_combination -hq
  rw [hval]
  exact ((isAlgebraic_intCast (2 * a)).mul hSalg).sub (isAlgebraic_rat q)

/-- The side conditions of `B_transcendental` for an irrational or non-real `d`. -/
lemma conds_of_not_rat (x : ℚ) (d : ℂ) (hnq : ∀ q : ℚ, d ≠ q) :
    d ≠ 0 ∧ (∀ n : ℤ, (x : ℂ) - d ≠ n) ∧ (∀ n : ℤ, (x : ℂ) + d ≠ n) ∧ (∀ n : ℤ, 2 * d ≠ n) := by
  refine ⟨fun h => hnq 0 (by simpa using h), fun n h => hnq (x - n) ?_, fun n h => hnq (n - x) ?_,
    fun n h => hnq (n / 2) ?_⟩
  · push_cast; linear_combination -h
  · push_cast; linear_combination h
  · push_cast; linear_combination h / 2

/-- The rational number `D / (4 a ^ 2)` is a square only if `D` is. -/
lemma isSquare_of_div (D a : ℤ) (ha : a ≠ 0) (h : IsSquare ((D : ℚ) / (4 * a ^ 2))) : IsSquare D := by
  obtain ⟨q, hq⟩ := h
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  rw [← Rat.isSquare_intCast_iff]
  refine ⟨2 * a * q, ?_⟩
  field_simp at hq
  linear_combination hq

/-- **Target 4 (headline A).** Given Schanuel: if `a ∣ b` and `D = b ^ 2 - 4ac > 0` is not a square, then
`∑_{n ≥ 0} 1 / (a n ^ 2 + b n + c)` is transcendental. -/
theorem headline_A (hS : SchanuelStatement) (a b c : ℤ) (ha : a ≠ 0) (hab : a ∣ b)
    (hD : 0 < b ^ 2 - 4 * a * c) (hsq : ¬ IsSquare (b ^ 2 - 4 * a * c)) :
    Transcendental ℚ (∑' n : ℕ, 1 / ((a : ℝ) * n ^ 2 + b * n + c)) := by
  set D := b ^ 2 - 4 * a * c with hDdef
  have hr : ¬ IsSquare ((D : ℚ) / (4 * a ^ 2)) := fun h => hsq (isSquare_of_div D a ha h)
  set d : ℂ := ((Real.sqrt D / (2 * |(a : ℝ)|) : ℝ) : ℂ) with hddef
  have hDr : (0 : ℝ) ≤ D := by exact_mod_cast hD.le
  have hdR : (Real.sqrt D / (2 * |(a : ℝ)|)) ^ 2 = (D : ℝ) / (4 * a ^ 2) := by
    rw [div_pow, Real.sq_sqrt hDr, mul_pow, sq_abs]; ring
  have hd : d ^ 2 = ((D : ℤ) : ℂ) / (4 * a ^ 2) := by
    rw [hddef, ← Complex.ofReal_pow, hdR]; push_cast; ring
  have hd' : d ^ 2 = (((D : ℚ) / (4 * a ^ 2) : ℚ) : ℂ) := by rw [hd]; push_cast; ring
  have hnq := not_rat_of_sq _ d hd' hr
  have hdalg : IsAlgebraic ℚ d := IsAlgebraic.of_pow two_pos (by rw [hd']; exact isAlgebraic_rat _)
  obtain ⟨hd0, h1, h2, h3⟩ := conds_of_not_rat ((b : ℚ) / (2 * a)) d hnq
  exact transcendental_of_B a b c ha hab d hd hr
    (B_transcendental _ d hdalg hd0 h1 h2 h3 (pi_not_cl_of_schanuel hS d hdalg hnq))

/-- **Target 5 (headline B).** Given Nesterenko: if `a ∣ b` and `D = b ^ 2 - 4ac < 0`, then
`∑_{n ≥ 0} 1 / (a n ^ 2 + b n + c)` is transcendental. -/
theorem headline_B (hN : NesterenkoStatement) (a b c : ℤ) (ha : a ≠ 0) (hab : a ∣ b)
    (hD : b ^ 2 - 4 * a * c < 0) :
    Transcendental ℚ (∑' n : ℕ, 1 / ((a : ℝ) * n ^ 2 + b * n + c)) := by
  set D := b ^ 2 - 4 * a * c with hDdef
  set m : ℕ := D.natAbs with hm
  have hmD : (m : ℤ) = -D := by rw [hm]; omega
  have hmpos : 0 < m := by omega
  have hmR : (m : ℝ) = -(D : ℝ) := by exact_mod_cast hmD
  have hr : ¬ IsSquare ((D : ℚ) / (4 * a ^ 2)) := by
    rintro ⟨q, hq⟩
    have : (D : ℚ) / (4 * a ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hD) (by positivity)
    nlinarith [mul_self_nonneg q]
  have haR : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  set y : ℝ := Real.sqrt m / (2 * |(a : ℝ)|) with hy
  set d : ℂ := I * (y : ℂ) with hddef
  have hyR : y ^ 2 = (m : ℝ) / (4 * a ^ 2) := by
    rw [hy, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, sq_abs]; ring
  have hd : d ^ 2 = ((D : ℤ) : ℂ) / (4 * a ^ 2) := by
    have : (y : ℂ) ^ 2 = (m : ℂ) / (4 * a ^ 2) := by exact_mod_cast hyR
    rw [hddef, mul_pow, I_sq, this]
    have hmC : (m : ℂ) = -(D : ℂ) := by exact_mod_cast hmD
    rw [hmC]; ring
  have hd' : d ^ 2 = (((D : ℚ) / (4 * a ^ 2) : ℚ) : ℂ) := by rw [hd]; push_cast; ring
  have hnq := not_rat_of_sq _ d hd' hr
  have hdalg : IsAlgebraic ℚ d := IsAlgebraic.of_pow two_pos (by rw [hd']; exact isAlgebraic_rat _)
  obtain ⟨hd0, h1, h2, h3⟩ := conds_of_not_rat ((b : ℚ) / (2 * a)) d hnq
  -- `E ^ |a| * e^{π √m} = 1`, so `E` is algebraic over `ℚ[e^{π √m}]`
  set E := cexp (2 * π * I * d) with hE
  set E' : ℂ := ((Real.exp (Real.pi * Real.sqrt m) : ℝ) : ℂ) with hE'
  set k := a.natAbs with hk
  have hkpos : 0 < k := Int.natAbs_pos.mpr ha
  have hkR : (k : ℝ) = |(a : ℝ)| := by rw [hk, Nat.cast_natAbs, Int.cast_abs]
  have hky : (k : ℝ) * y = Real.sqrt m / 2 := by
    rw [hkR, hy]; field_simp
  have hEk : E ^ k = E'⁻¹ := by
    rw [hE, hE', ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_neg]
    congr 1
    have hkyC : (k : ℂ) * (y : ℂ) = ((Real.sqrt m : ℝ) : ℂ) / 2 := by exact_mod_cast hky
    rw [hddef]
    push_cast
    linear_combination (2 * π * I * I) * hkyC + (π * (Real.sqrt m : ℂ)) * I_sq
  have hEcl : Cl {E'} E := by
    refine IsAlgebraic.of_pow hkpos ?_
    rw [hEk]
    exact (Cl.of_mem rfl).inv
  exact transcendental_of_B a b c ha hab d hd hr
    (B_transcendental _ d hdalg hd0 h1 h2 h3 (pi_not_cl_of_nesterenko hN m hmpos E hEcl))

/-- **Target 3 (the bilateral value, under Schanuel).** For rational `u` and `d ^ 2 = r` rational but not a
rational square, `B d u` is transcendental. -/
theorem bilateral_transcendental (hS : SchanuelStatement) (u r : ℚ) (d : ℂ) (hd : d ^ 2 = r)
    (hr : ¬ IsSquare r) : Transcendental ℚ (B d u) := by
  have hnq := not_rat_of_sq r d hd hr
  have hdalg : IsAlgebraic ℚ d := IsAlgebraic.of_pow two_pos (by rw [hd]; exact isAlgebraic_rat _)
  obtain ⟨hd0, h1, h2, h3⟩ := conds_of_not_rat u d hnq
  exact B_transcendental u d hdalg hd0 h1 h2 h3 (pi_not_cl_of_schanuel hS d hdalg hnq)

/-! ### Target 6: `D = 0` -/

lemma F_zero_one : F 0 1 = (π : ℂ) ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [range_one, sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  have h' := (Complex.hasSum_ofReal).mpr h
  rw [F]
  refine HasSum.tsum_eq ?_
  convert h' using 1
  · funext n; push_cast; ring
  · push_cast; ring

lemma F_zero_half : F 0 (1 / 2) = (π : ℂ) ^ 2 / 2 := by
  set f : ℕ → ℝ := fun k => 1 / (k : ℝ) ^ 2 with hf
  have he : HasSum (fun k => f (2 * k)) (π ^ 2 / 24) := by
    have := hasSum_zeta_two.mul_left (1 / 4)
    convert this using 1
    · funext k; simp only [hf]; push_cast; ring
    · ring
  have ho : Summable fun k => f (2 * k + 1) :=
    hasSum_zeta_two.summable.comp_injective fun i j hij => by simpa using hij
  have hsum := tsum_even_add_odd he.summable ho
  rw [he.tsum_eq, hasSum_zeta_two.tsum_eq] at hsum
  have hodd : ∑' k, f (2 * k + 1) = π ^ 2 / 8 := by linarith
  have hterm : ∀ n : ℕ, 1 / (((n : ℂ) + 1 / 2) ^ 2 - 0 ^ 2) = ((4 * f (2 * n + 1) : ℝ) : ℂ) := by
    intro n
    simp only [hf]
    push_cast
    have : (2 * (n : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < 2 * n + 1 := by positivity
      exact_mod_cast this.ne'
    field_simp
    ring
  rw [F, tsum_congr hterm, ← Complex.ofReal_tsum, tsum_mul_left, hodd]
  push_cast
  ring

/-- **Target 6 (headline C).** Given Lindemann: if `a ∣ b` and `D = b ^ 2 - 4ac = 0`, then
`∑_{n ≥ 0} 1 / (a n ^ 2 + b n + c)` is transcendental. -/
theorem headline_C (hL : LindemannStatement) (a b c : ℤ) (ha : a ≠ 0) (hab : a ∣ b)
    (hD : b ^ 2 - 4 * a * c = 0) :
    Transcendental ℚ (∑' n : ℕ, 1 / ((a : ℝ) * n ^ 2 + b * n + c)) := by
  have hd : (0 : ℂ) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) / (4 * a ^ 2) := by rw [hD]; simp
  have hS := ofReal_tsum_term a b c ha 0 hd
  have hπ : Transcendental ℚ ((π : ℂ) ^ 2) :=
    ((transcendental_algebraMap_iff (A := ℂ) (algebraMap ℝ ℂ).injective).mpr hL).pow two_pos
  have hd0 : (0 : ℂ) ^ 2 = ((0 : ℚ) : ℂ) := by simp
  obtain ⟨e, rfl⟩ := hab
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hxe : ((a * e : ℤ) : ℂ) / (2 * a) = ((e / 2 : ℚ) : ℂ) := by push_cast; field_simp
  rw [hxe] at hS
  -- `F 0 x = q + c π ^ 2` with `c ≠ 0` rational
  obtain ⟨q, c', hc', hF⟩ : ∃ q c' : ℚ, c' ≠ 0 ∧ F 0 ((e / 2 : ℚ) : ℂ) = q + c' * (π : ℂ) ^ 2 := by
    obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' e
    · obtain ⟨q, hq⟩ := F_sub_shift_rat (((2 * n : ℤ) : ℚ) / 2) 0 0 hd0 (1 - n)
      refine ⟨q, 1 / 6, by norm_num, ?_⟩
      have e1 : ((((2 * n : ℤ) : ℚ) / 2 : ℚ) : ℂ) + ((1 - n : ℤ) : ℂ) = 1 := by push_cast; ring
      rw [e1, F_zero_one] at hq
      push_cast at hq ⊢
      linear_combination hq
    · obtain ⟨q, hq⟩ := F_sub_shift_rat (((2 * n + 1 : ℤ) : ℚ) / 2) 0 0 hd0 (-n)
      refine ⟨q, 1 / 2, by norm_num, ?_⟩
      have e1 : ((((2 * n + 1 : ℤ) : ℚ) / 2 : ℚ) : ℂ) + ((-n : ℤ) : ℂ) = 1 / 2 := by push_cast; ring
      rw [e1, F_zero_half] at hq
      push_cast at hq ⊢
      linear_combination hq
  apply transcendental_of_ofReal
  intro hSalg
  apply hπ
  have hc'C : (c' : ℂ) ≠ 0 := by exact_mod_cast hc'
  have hval : (π : ℂ) ^ 2 =
      ((a : ℂ) * ((∑' n : ℕ, term a (a * e) c n : ℝ) : ℂ) - q) / c' := by
    rw [hS, hF]; field_simp; ring
  rw [hval]
  rw [div_eq_mul_inv, ← Rat.cast_inv]
  exact (((isAlgebraic_intCast a).mul hSalg).sub (isAlgebraic_rat q)).mul (isAlgebraic_rat c'⁻¹)

end QuadraticReciprocalSums
