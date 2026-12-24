-- Copyright (c) 2026 Vít Plánočka. MIT license, see NOTICE.md.
import SawBound.Factorization

/-!
# Layer 3 — the main theorem

`mu_ge_of_certificate`:  a coefficientwise undercount `atil ≤ a` of the irreducible-bridge
counts whose generating function reaches `1` at some `x₀ > 0` proves `mu ≥ 1/x₀`.
-/

namespace SawBound

open Filter Finset Finset.HasAntidiagonal

/-! ## §1 Elementary counting facts -/

theorem card_Step : Fintype.card Step = 4 := rfl

/-- Every bridge is a self-avoiding walk. -/
theorem b_le_c (n : ℕ) : b n ≤ c n := by
  apply Fintype.card_le_of_injective
    (fun p : {f : Walk n // IsBridge (toList f)} =>
      (⟨p.1, p.2.2.1⟩ : {f : Walk n // IsSAW (toList f)}))
  intro p q h
  simpa [Subtype.ext_iff] using h

/-- There are only `4 ^ n` walks of length `n` at all. -/
theorem c_le_four_pow (n : ℕ) : c n ≤ 4 ^ n := by
  have h1 : c n ≤ Fintype.card (Walk n) := Fintype.card_subtype_le _
  have h2 : Fintype.card (Walk n) = 4 ^ n := by
    simp [Walk, card_Step]
  exact h2 ▸ h1

/-- The sequence whose `limsup` defines `mu` is bounded above by `4`. -/
theorem cRoot_le_four (n : ℕ) : (c n : ℝ) ^ ((1 : ℝ) / n) ≤ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcn : (c n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast c_le_four_pow n
    calc (c n : ℝ) ^ ((1 : ℝ) / n)
        ≤ ((4 : ℝ) ^ n) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (by positivity) hcn (by positivity)
      _ = 4 := by
          rw [← Real.rpow_natCast (4 : ℝ) n, ← Real.rpow_mul (by norm_num),
            mul_one_div, div_self (ne_of_gt hn'), Real.rpow_one]

/-- Sanity cross-check, proved outright (no Layer-2 input): `mu ≤ 4`.  This also confirms
that the `limsup` defining `mu` is a genuine limsup and not the `sInf ∅ = 0` junk value —
the set `{a | ∀ᶠ n, (c n)^(1/n) ≤ a}` is nonempty and bounded below. -/
theorem mu_le_four : mu ≤ 4 :=
  Filter.limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop
      (fun n => Real.rpow_nonneg (Nat.cast_nonneg (c n)) _))
    (Eventually.of_forall cRoot_le_four)

/-! ## §2 The analytic heart: divergence at `x` forces `mu ≥ 1/x`.

This is Cauchy–Hadamard in the only direction we need, and involves no bridge theory.
-/

/-- **Root test / Cauchy–Hadamard.** If `∑ c n xⁿ` diverges at some `x > 0`, then the
radius of convergence is at most `x`, i.e. `1/x ≤ mu`. -/
theorem mu_ge_of_not_summable {x : ℝ} (hx : 0 < x)
    (hdiv : ¬ Summable fun n => (c n : ℝ) * x ^ n) : 1 / x ≤ mu := by
  by_contra hcon
  rw [not_le] at hcon
  -- `hcon : mu < 1 / x`.  Pick `r` with `max mu 0 < r < 1/x`.
  have hxinv : (0 : ℝ) < 1 / x := by positivity
  obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hcon hxinv)
  have hmur : Filter.limsup (fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n)) atTop < r :=
    lt_of_le_of_lt (le_max_left _ _) hr1
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (le_max_right _ _) hr1
  have hrx : r * x < 1 := by rwa [← lt_div_iff₀ hx]
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n)) :=
    isBoundedUnder_of ⟨4, cRoot_le_four⟩
  have hev : ∀ᶠ n : ℕ in atTop, (c n : ℝ) ^ ((1 : ℝ) / n) < r :=
    eventually_lt_of_limsup_lt hmur hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  apply hdiv
  rw [← summable_nat_add_iff N]
  have hgeo : Summable fun n : ℕ => (r * x) ^ (n + N) := by
    simpa [pow_add] using
      (summable_geometric_of_lt_one (mul_pos hr0 hx).le hrx).mul_right ((r * x) ^ N)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le _)) (fun n => ?_) hgeo
  obtain ⟨h1, h2⟩ := hN (n + N) (Nat.le_add_left _ _)
  set m := n + N with hm
  have hm0 : 0 < m := h2
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hbase : (0 : ℝ) ≤ (c m : ℝ) ^ ((1 : ℝ) / m) := Real.rpow_nonneg (by positivity) _
  have hid : ((c m : ℝ) ^ ((1 : ℝ) / m)) ^ (m : ℝ) = (c m : ℝ) := by
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ (ne_of_gt hmpos),
      Real.rpow_one]
  have hlt : (c m : ℝ) < r ^ m := by
    have h := Real.rpow_lt_rpow hbase h1 hmpos
    rwa [hid, Real.rpow_natCast] at h
  calc (c m : ℝ) * x ^ m ≤ r ^ m * x ^ m :=
        mul_le_mul_of_nonneg_right hlt.le (pow_nonneg hx.le _)
    _ = (r * x) ^ m := (mul_pow r x m).symm

/-! ## §3 Coefficientwise powers of a generating function -/

/-- `convPow f k n` is the `n`-th coefficient of `(∑ f n xⁿ)ᵏ`.  Combinatorially, if `f n`
counts objects of size `n`, then `convPow f k n` counts `k`-tuples of objects of total
size `n`. -/
def convPow (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun n => if n = 0 then 1 else 0
  | (k + 1) => fun n => ∑ p ∈ antidiagonal n, convPow f k p.1 * f p.2

theorem convPow_zero (f : ℕ → ℕ) (n : ℕ) :
    convPow f 0 n = if n = 0 then 1 else 0 := rfl

theorem convPow_succ (f : ℕ → ℕ) (k n : ℕ) :
    convPow f (k + 1) n = ∑ p ∈ antidiagonal n, convPow f k p.1 * f p.2 := rfl

/-- Coefficientwise domination is preserved by coefficientwise powers. -/
theorem convPow_mono {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) : ∀ (k n : ℕ),
    convPow f k n ≤ convPow g k n := by
  intro k
  induction k with
  | zero => intro n; simp [convPow_zero]
  | succ k ih =>
      intro n
      rw [convPow_succ, convPow_succ]
      exact Finset.sum_le_sum fun p _ => Nat.mul_le_mul (ih p.1) (h p.2)

/-- If `f 0 = 0` then a `k`-tuple of nonempty objects has total size at least `k`. -/
theorem convPow_eq_zero_of_lt {f : ℕ → ℕ} (hf : f 0 = 0) :
    ∀ (k n : ℕ), n < k → convPow f k n = 0 := by
  intro k
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
      intro n h
      rw [convPow_succ]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · rw [h2, hf, Nat.mul_zero]
      · rw [ih p.1 (by omega), Nat.zero_mul]

/-! ### Discharging the Layer-2 obligation

Layer 2 (`SawBound/Factorization.lean`) proves `renewal_le_b`: if `f` undercounts the
irreducible-bridge counts then `renewal f n ≤ b n`, where `renewal` is the coefficientwise
renewal transform `[xⁿ] ∑_{k≥0} F(x)ᵏ`.  What Layer 3 needs is phrased with `convPow`, the
`k`-fold convolution.  The two are connected by the obvious identity — the renewal
transform is the sum of the convolution powers — and only the `≤` direction is required.

Note Layer 2 never had to prove that every bridge factors (surjectivity); `renewal_le_b`
is an inequality, which is exactly what survives here. -/

/-- `convPow f k 0` is `1` at `k = 0` and `0` afterwards, provided `f 0 = 0`. -/
theorem convPow_at_zero (f : ℕ → ℕ) (hf0 : f 0 = 0) :
    ∀ k, convPow f k 0 = if k = 0 then 1 else 0 := by
  intro k
  induction k with
  | zero => simp [convPow_zero]
  | succ k ih =>
    rw [convPow_succ]
    simp only [Nat.succ_ne_zero, if_false]
    rw [Finset.sum_eq_zero]
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have hp2 : p.2 = 0 := by omega
    rw [hp2, hf0, Nat.mul_zero]

/-- Partial sums of the convolution powers are bounded by the renewal transform. -/
theorem sum_range_convPow_le_renewal (f : ℕ → ℕ) (hf0 : f 0 = 0) :
    ∀ n K, ∑ k ∈ Finset.range K, convPow f k n ≤ renewal f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K
    match n with
    | 0 =>
      rw [renewal]
      calc ∑ k ∈ Finset.range K, convPow f k 0
          = ∑ k ∈ Finset.range K, (if k = 0 then 1 else 0) :=
            Finset.sum_congr rfl (fun k _ => convPow_at_zero f hf0 k)
        _ ≤ 1 := by
            rw [Finset.sum_ite_eq' (Finset.range K) 0 (fun _ => 1)]
            split <;> simp
    | (m + 1) =>
      match K with
      | 0 => simp
      | (J + 1) =>
        rw [Finset.sum_range_succ']
        have h0 : convPow f 0 (m + 1) = 0 := by simp [convPow_zero]
        rw [h0, Nat.add_zero]
        have step : ∀ k, convPow f (k + 1) (m + 1)
            = ∑ p ∈ antidiagonal (m + 1), convPow f k p.1 * f p.2 :=
          fun k => convPow_succ f k (m + 1)
        calc ∑ k ∈ Finset.range J, convPow f (k + 1) (m + 1)
            = ∑ k ∈ Finset.range J, ∑ p ∈ antidiagonal (m + 1), convPow f k p.1 * f p.2 :=
              Finset.sum_congr rfl (fun k _ => step k)
          _ = ∑ p ∈ antidiagonal (m + 1), ∑ k ∈ Finset.range J, convPow f k p.1 * f p.2 :=
              Finset.sum_comm
          _ = ∑ p ∈ antidiagonal (m + 1), (∑ k ∈ Finset.range J, convPow f k p.1) * f p.2 :=
              Finset.sum_congr rfl (fun p _ => (Finset.sum_mul _ _ _).symm)
          _ ≤ ∑ p ∈ antidiagonal (m + 1), renewal f p.1 * f p.2 := by
              refine Finset.sum_le_sum (fun p hp => ?_)
              rw [HasAntidiagonal.mem_antidiagonal] at hp
              rcases Nat.eq_zero_or_pos p.2 with h2 | h2
              · rw [h2, hf0, Nat.mul_zero, Nat.mul_zero]
              · exact Nat.mul_le_mul_right _ (ih p.1 (by omega) J)
          _ = renewal f (m + 1) := by
              rw [Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun i j => renewal f i * f j) (m + 1),
                  Finset.sum_range_succ]
              have hlast : f (m + 1 - (m + 1)) = 0 := by
                simp only [Nat.sub_self]; exact hf0
              rw [hlast, Nat.mul_zero, Nat.add_zero, renewal,
                  ← Finset.sum_range_reflect (fun j => renewal f j * f (m + 1 - j)) (m + 1)]
              refine Finset.sum_congr rfl (fun j hj => ?_)
              simp only [Finset.mem_range] at hj
              have e2 : m + 1 - (m + 1 - 1 - j) = j + 1 := by omega
              have e1 : m + 1 - 1 - j = m - j := by omega
              rw [e2, e1, Nat.mul_comm]

/-- **The Layer-2 obligation, discharged.**  Follows from Layer 2's `renewal_le_b`
together with the identity above. -/
theorem sum_convPow_a_le_b (K n : ℕ) : ∑ k ∈ Finset.Icc 1 K, convPow a k n ≤ b n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hz : ∀ k ∈ Finset.Icc 1 K, convPow a k 0 = 0 := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      rw [convPow_at_zero a (by decide) k]
      simp [hk0]
    calc ∑ k ∈ Finset.Icc 1 K, convPow a k 0
        = ∑ _k ∈ Finset.Icc 1 K, 0 := Finset.sum_congr rfl hz
      _ = 0 := Finset.sum_const_zero
      _ ≤ b 0 := Nat.zero_le _
  · refine le_trans ?_ (renewal_le_b (f := a) (fun _ => le_refl _) n hn)
    refine le_trans (Finset.sum_le_sum_of_subset ?_)
      (sum_range_convPow_le_renewal a (by decide) n (K + 1))
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega

/-- Convenience: the interface follows from the equality form of unique factorisation. -/
theorem sum_convPow_a_le_b_of_factorization
    (ha0 : a 0 = 0) (hfact : ∀ n, b n = ∑ k ∈ Finset.Icc 1 n, convPow a k n)
    (K n : ℕ) : ∑ k ∈ Finset.Icc 1 K, convPow a k n ≤ b n := by
  rw [hfact n]
  rcases le_total K n with h | h
  · exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)
  · have hz : ∀ k ∈ Finset.Icc 1 K, k ∉ Finset.Icc 1 n → convPow a k n = 0 := by
      intro k hk hk'
      simp only [Finset.mem_Icc, not_and, not_le] at hk hk'
      exact convPow_eq_zero_of_lt ha0 k n (hk' hk.1)
    rw [Finset.sum_subset (Finset.Icc_subset_Icc_right h) hz]

/-! ## §5 The main theorem -/

/-- The generating function of `convPow atil k` at `x₀` is the `k`-th power of the
generating function of `atil` — with summability, by the Cauchy product for absolutely
convergent series. -/
theorem summable_convPow_and_tsum {atil : ℕ → ℕ} {x0 : ℝ} (hx0 : 0 ≤ x0)
    (hsum : Summable fun n => (atil n : ℝ) * x0 ^ n) (k : ℕ) :
    (Summable fun n => (convPow atil k n : ℝ) * x0 ^ n) ∧
      ∑' n, (convPow atil k n : ℝ) * x0 ^ n
        = (∑' n, (atil n : ℝ) * x0 ^ n) ^ k := by
  induction k with
  | zero =>
      have hfun : (fun n => (convPow atil 0 n : ℝ) * x0 ^ n)
          = fun n : ℕ => if n = 0 then (1 : ℝ) else 0 := by
        funext n
        rw [convPow_zero]
        split_ifs with h
        · simp [h]
        · simp
      rw [hfun, pow_zero]
      exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable, (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq⟩
  | succ k ih =>
      obtain ⟨hsk, htk⟩ := ih
      have hFn : Summable fun n => ‖(convPow atil k n : ℝ) * x0 ^ n‖ :=
        hsk.congr fun n =>
          (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))).symm
      have hGn : Summable fun n => ‖(atil n : ℝ) * x0 ^ n‖ :=
        hsum.congr fun n =>
          (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))).symm
      have hkey : (fun n => (convPow atil (k + 1) n : ℝ) * x0 ^ n)
          = fun n => ∑ p ∈ antidiagonal n,
              ((convPow atil k p.1 : ℝ) * x0 ^ p.1) * ((atil p.2 : ℝ) * x0 ^ p.2) := by
        funext n
        rw [convPow_succ, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        subst hp
        push_cast
        rw [pow_add]
        ring
      rw [hkey]
      refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hFn hGn).of_norm, ?_⟩
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hFn hGn, htk, pow_succ]

/-- **Main theorem (undercount ⟹ lower bound).**

If `atil n ≤ a n` for every `n` (a coefficientwise undercount of the irreducible-bridge
counts) and `∑ atil n x₀ⁿ` converges at some `x₀ > 0` to a value `≥ 1`, then
`mu ≥ 1 / x₀`. -/
theorem mu_ge_of_certificate (atil : ℕ → ℕ) (x0 : ℝ) (hx0 : 0 < x0)
    (hdom : ∀ n, atil n ≤ a n)
    (hsummable : Summable fun n => (atil n : ℝ) * x0 ^ n)
    (hS : 1 ≤ ∑' n, (atil n : ℝ) * x0 ^ n) :
    1 / x0 ≤ mu := by
  refine mu_ge_of_not_summable hx0 (fun hc => ?_)
  set S : ℝ := ∑' n, (atil n : ℝ) * x0 ^ n with hSdef
  set C : ℝ := ∑' n, (c n : ℝ) * x0 ^ n with hCdef
  have hsk : ∀ k : ℕ, Summable fun n => (convPow atil k n : ℝ) * x0 ^ n :=
    fun k => (summable_convPow_and_tsum hx0.le hsummable k).1
  -- For every `K`, `K ≤ ∑_{k=1}^K S^k ≤ C`.
  have key : ∀ K : ℕ, (K : ℝ) ≤ C := by
    intro K
    have h1 : (K : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, S ^ k := by
      calc (K : ℝ) = ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.Icc 1 K, S ^ k :=
            Finset.sum_le_sum fun k _ => one_le_pow₀ hS
    have h2 : ∑ k ∈ Finset.Icc 1 K, S ^ k
        = ∑' n, ∑ k ∈ Finset.Icc 1 K, (convPow atil k n : ℝ) * x0 ^ n := by
      rw [Summable.tsum_finsetSum (fun k _ => hsk k)]
      exact Finset.sum_congr rfl fun k _ =>
        ((summable_convPow_and_tsum hx0.le hsummable k).2).symm
    have hcoef : ∀ n : ℕ,
        ∑ k ∈ Finset.Icc 1 K, (convPow atil k n : ℝ) * x0 ^ n ≤ (c n : ℝ) * x0 ^ n := by
      intro n
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0.le n)
      have hnat : ∑ k ∈ Finset.Icc 1 K, convPow atil k n ≤ c n :=
        le_trans (le_trans (Finset.sum_le_sum fun k _ => convPow_mono hdom k n)
          (sum_convPow_a_le_b K n)) (b_le_c n)
      exact_mod_cast hnat
    have hLsum : Summable fun n => ∑ k ∈ Finset.Icc 1 K, (convPow atil k n : ℝ) * x0 ^ n :=
      (hasSum_sum fun k _ => (hsk k).hasSum).summable
    calc (K : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, S ^ k := h1
      _ = ∑' n, ∑ k ∈ Finset.Icc 1 K, (convPow atil k n : ℝ) * x0 ^ n := h2
      _ ≤ C := Summable.tsum_le_tsum hcoef hLsum hc
  obtain ⟨K, hK⟩ := exists_nat_gt C
  exact absurd (key K) (not_le.mpr hK)

/-! ## §6 Downstream-friendly restatements -/

/-- The summability hypothesis of `mu_ge_of_certificate` is in fact redundant: if the
series does not converge then `∑'` is `0` by mathlib's convention, contradicting `hS`.
Layer 5 may use whichever form is convenient.  (Note that `mu_ge_of_finset_certificate`
below genuinely *does* need summability: a finite partial sum reaching `1` says nothing
about convergence.) -/
theorem mu_ge_of_certificate' (atil : ℕ → ℕ) (x0 : ℝ) (hx0 : 0 < x0)
    (hdom : ∀ n, atil n ≤ a n)
    (hS : 1 ≤ ∑' n, (atil n : ℝ) * x0 ^ n) :
    1 / x0 ≤ mu := by
  by_cases h : Summable fun n => (atil n : ℝ) * x0 ^ n
  · exact mu_ge_of_certificate atil x0 hx0 hdom h hS
  · rw [tsum_eq_zero_of_not_summable h] at hS; linarith

/-- `a 0 = 0`: the empty walk is not a bridge.  Recorded here because it is exactly what
makes the Layer 2 obligation `sum_convPow_a_le_b` true *for every* `K`: a `k`-tuple of
irreducible bridges of total length `n` must have `k ≤ n`. -/
theorem a_zero : a 0 = 0 := by decide

/-- Certificate form for Layer 5: a **finite** partial sum reaching `1` suffices.  (The
summability hypothesis is still needed — it is the "`λ(x₀) < 1`" check of the pipeline.) -/
theorem mu_ge_of_finset_certificate (atil : ℕ → ℕ) (x0 : ℝ) (hx0 : 0 < x0)
    (hdom : ∀ n, atil n ≤ a n)
    (hsummable : Summable fun n => (atil n : ℝ) * x0 ^ n)
    (F : Finset ℕ) (hF : 1 ≤ ∑ n ∈ F, (atil n : ℝ) * x0 ^ n) :
    1 / x0 ≤ mu := by
  refine mu_ge_of_certificate atil x0 hx0 hdom hsummable (le_trans hF ?_)
  exact Summable.sum_le_tsum F
    (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le n)) hsummable

/-- Division-free restatement: to certify `mu0 ≤ mu` it suffices to exhibit `x₀ > 0` with
`mu0 * x₀ ≤ 1` together with an undercount whose generating function reaches `1` at `x₀`.
This is the shape a rational certificate `mu0 = 2^27 / 51084052`, `x₀ = 51084052 / 2^27`
takes. -/
theorem le_mu_of_certificate (atil : ℕ → ℕ) (mu0 x0 : ℝ) (hx0 : 0 < x0)
    (hmu0 : mu0 * x0 ≤ 1)
    (hdom : ∀ n, atil n ≤ a n)
    (hsummable : Summable fun n => (atil n : ℝ) * x0 ^ n)
    (hS : 1 ≤ ∑' n, (atil n : ℝ) * x0 ^ n) :
    mu0 ≤ mu :=
  le_trans ((le_div_iff₀ hx0).mpr hmu0)
    (mu_ge_of_certificate atil x0 hx0 hdom hsummable hS)

end SawBound
