import LeanProofs.Slit236.Endpoint01

/-!
# Stanley's Problems 236–237: Shapiro's identity `∑_k C_{2k} C_{2n-2k} = 4^n C_n`

The note cites this identity (Hajnal and Nagy give a bijective proof). Here it is proved from the Catalan recursion
with series. Let `D = ∑ C_n X^n`, so `X D^2 = D - 1`, and `D' (X) = D(-X)`. With `u = 1 - 2XD` and `v = 1 + 2XD'`,
`u^2 = 1 - 4X` and `v^2 = 1 + 4X`, and the even part `E = (D + D')/2` satisfies `2X(D + D') = v - u`. From
`(uv)^2 = 1 - 16X^2` one gets `E^2 = 1 + 4X^2 E^4`, the equation of `∑ 4^n C_n X^{2n}`; comparing coefficients
(`coeff_Q`) gives **`shapiro`**, and with it 236(a) in closed form (**`a01`**: `a_{0,1}(2n+1) = 4^n C_n`) and 236(e)
(**`aB00`**: `ā_{0,0}(2n) = 2·4^n C_n - C_{2n+1}`).
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset PowerSeries

lemma ps_two_ne_zero : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h; have := congrArg (coeff 0) h; rw [← map_ofNat C 2, coeff_C, if_pos rfl] at this; norm_num at this

lemma ps_four : (4 : PowerSeries ℚ) = C 4 := (map_ofNat C 4).symm

lemma D_rel : X * Dser ^ 2 = Dser - 1 := by
  ext n
  rw [map_sub, coeff_one]
  rcases n with _ | n
  · simp [Dser]
  · rw [coeff_succ_X_mul, pow_two, coeff_mul, Dser, coeff_mk, catalan_succ']
    simp only [coeff_mk]; push_cast; simp

lemma Dm_rel : -(X * (rescale (-1 : ℚ) Dser) ^ 2) = rescale (-1 : ℚ) Dser - 1 := by
  have h := congrArg (rescale (-1 : ℚ)) D_rel
  rw [map_mul, map_pow, rescale_X, map_sub, map_one] at h
  rw [← h, map_neg, map_one]; ring

/-- The even part `E` of `D`, written as `D + D'` (twice `E`). -/
noncomputable def Sser : PowerSeries ℚ := Dser + rescale (-1 : ℚ) Dser

lemma S_rel : X ^ 2 * Sser ^ 4 = Sser ^ 2 - 4 := by
  set D := Dser
  set B := rescale (-1 : ℚ) Dser
  have hD := D_rel
  have hB := Dm_rel
  set u := 1 - 2 * X * D
  set v := 1 + 2 * X * B
  have hu : u ^ 2 = 1 - 4 * X := by
    have : u ^ 2 = 1 - 4 * X * D + 4 * (X * D ^ 2) * X := by simp only [u]; ring
    rw [this, hD]; ring
  have hv : v ^ 2 = 1 + 4 * X := by
    have : v ^ 2 = 1 + 4 * X * B - 4 * (-(X * B ^ 2)) * X := by simp only [v]; ring
    rw [this, hB]; ring
  have hs : 2 * X * Sser = v - u := by simp only [Sser, u, v, D, B]; ring
  set w := u * v
  have hw : w ^ 2 = 1 - 16 * X ^ 2 := by
    have : w ^ 2 = u ^ 2 * v ^ 2 := by simp only [w]; ring
    rw [this, hu, hv]; ring
  have h3 : 2 * X ^ 2 * Sser ^ 2 = 1 - w := by
    have : 2 * (2 * X ^ 2 * Sser ^ 2) = 2 * (1 - w) := by
      have e : 2 * (2 * X ^ 2 * Sser ^ 2) = (2 * X * Sser) ^ 2 := by ring
      rw [e, hs]
      have : (v - u) ^ 2 = u ^ 2 + v ^ 2 - 2 * w := by simp only [w]; ring
      rw [this, hu, hv]; ring
    exact mul_left_cancel₀ ps_two_ne_zero this
  have hX : (X : PowerSeries ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
  have h4 : Sser ^ 2 * (1 + w) = 8 := by
    have : X ^ 2 * (2 * (Sser ^ 2 * (1 + w))) = X ^ 2 * 16 := by
      have e : X ^ 2 * (2 * (Sser ^ 2 * (1 + w))) = (2 * X ^ 2 * Sser ^ 2) * (1 + w) := by ring
      rw [e, h3]
      have : (1 - w) * (1 + w) = 1 - w ^ 2 := by ring
      rw [this, hw]; ring
    have := mul_left_cancel₀ hX this
    have e2 : (2 : PowerSeries ℚ) * (Sser ^ 2 * (1 + w)) = 2 * 8 := by rw [this]; norm_num
    exact mul_left_cancel₀ ps_two_ne_zero e2
  have : 2 * (X ^ 2 * Sser ^ 4) = 2 * (Sser ^ 2 - 4) := by
    have e : 2 * (X ^ 2 * Sser ^ 4) = Sser ^ 2 * (2 * X ^ 2 * Sser ^ 2) := by ring
    rw [e, h3]
    have e2 : Sser ^ 2 * (1 - w) = 2 * Sser ^ 2 - Sser ^ 2 * (1 + w) := by ring
    rw [e2, h4]; ring
  exact mul_left_cancel₀ ps_two_ne_zero this

/-- `Q = E^2`. -/
noncomputable def Qs : PowerSeries ℚ := C (1 / 4 : ℚ) * Sser ^ 2

lemma Q_rel : Qs = 1 + 4 * X ^ 2 * Qs ^ 2 := by
  have h := S_rel
  have e : Qs = C (1 / 4 : ℚ) * Sser ^ 2 := rfl
  have hC : (C (1 / 4 : ℚ) : PowerSeries ℚ) * 4 = 1 := by
    rw [ps_four, ← map_mul]; norm_num
  calc Qs = C (1 / 4 : ℚ) * (Sser ^ 2 - 4) + C (1 / 4 : ℚ) * 4 := by rw [e]; ring
    _ = C (1 / 4 : ℚ) * (X ^ 2 * Sser ^ 4) + 1 := by rw [h, hC]
    _ = 1 + 4 * X ^ 2 * Qs ^ 2 := by
      rw [e]
      have : (4 : PowerSeries ℚ) * (C (1 / 4 : ℚ)) ^ 2 = C (1 / 4 : ℚ) := by
        rw [ps_four, ← map_pow, ← map_mul]; norm_num
      calc C (1 / 4 : ℚ) * (X ^ 2 * Sser ^ 4) + 1 = 1 + (4 * C (1 / 4 : ℚ) ^ 2) * X ^ 2 * Sser ^ 4 := by
            rw [this]; ring
        _ = _ := by ring

/-- Coefficients of `Q`: `4^k C_k` in degree `2k`, `0` in odd degree. -/
lemma coeff_Q : ∀ n, coeff n Qs = if Even n then 4 ^ (n / 2) * (catalan (n / 2) : ℚ) else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hrec : coeff n Qs = coeff n (1 + 4 * X ^ 2 * Qs ^ 2) := by rw [← Q_rel]
  rcases n with _ | _ | n
  · rw [hrec]; simp
  · rw [hrec]
    simp [map_add, coeff_one, ps_four, mul_assoc, coeff_C_mul,
      pow_two X, coeff_succ_X_mul]
  · rw [hrec, map_add, coeff_one, if_neg (by omega), zero_add,
      show (4 : PowerSeries ℚ) * X ^ 2 * Qs ^ 2 = C 4 * (X * (X * Qs ^ 2)) by rw [ps_four]; ring, coeff_C_mul,
      coeff_succ_X_mul, coeff_succ_X_mul, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Qs * coeff j Qs)]
    have hq : ∀ i ∈ range (n + 1), coeff i Qs * coeff (n - i) Qs =
        (if Even i then 4 ^ (i / 2) * (catalan (i / 2) : ℚ) else 0) *
        (if Even (n - i) then 4 ^ ((n - i) / 2) * (catalan ((n - i) / 2) : ℚ) else 0) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [ih i (by omega), ih (n - i) (by omega)]
    rw [Finset.sum_congr rfl hq]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [if_pos ⟨k + 1, by omega⟩, show (k + k + 2) / 2 = k + 1 by omega, ← two_mul,
        sum_even_odd_q, catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
      have hodd : ∑ i ∈ range k, (if Even (2 * i + 1) then 4 ^ ((2 * i + 1) / 2) * (catalan ((2 * i + 1) / 2) : ℚ)
          else 0) * (if Even (2 * k - (2 * i + 1)) then 4 ^ ((2 * k - (2 * i + 1)) / 2) *
          (catalan ((2 * k - (2 * i + 1)) / 2) : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨i, rfl⟩), zero_mul]
      rw [hodd, add_zero]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_pos ⟨i, by ring⟩, if_pos ⟨k - i, by omega⟩, show 2 * i / 2 = i by omega,
        show (2 * k - 2 * i) / 2 = k - i by omega]
      rw [show 4 ^ (k + 1) = 4 * (4 ^ i * 4 ^ (k - i) : ℚ) by rw [← pow_add, show i + (k - i) = k by omega]; ring]
      ring
    · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨k + 1, by ring⟩)]
      rw [Finset.sum_eq_zero fun i hi => ?_, mul_zero]
      rw [Finset.mem_range] at hi
      rcases Nat.even_or_odd i with he | ho
      · have hne : ¬ Even (2 * k + 1 - i) := by
          rw [Nat.not_even_iff_odd]
          obtain ⟨a, ha⟩ := he
          exact ⟨k - a, by omega⟩
        rw [if_neg hne, mul_zero]
      · rw [if_neg (show ¬ Even i from Nat.not_even_iff_odd.2 ho), zero_mul]

/-- **Shapiro's identity**: `H_n = ∑_k C_{2k} C_{2n-2k} = 4^n C_n`. -/
theorem shapiro (n : ℕ) : Hc n = 4 ^ n * cat n := by
  have hq := coeff_Q (2 * n)
  rw [if_pos ⟨n, by ring⟩, show 2 * n / 2 = n by omega] at hq
  rw [cat_eq_catalan, ← hq, Qs, coeff_C_mul, pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Sser * coeff j Sser), sum_even_odd_q, Hc]
  have hS : ∀ i, coeff i Sser = if Even i then 2 * (catalan i : ℚ) else 0 := by
    intro i
    rw [Sser, map_add, coeff_rescale, Dser, coeff_mk]
    rcases Nat.even_or_odd i with he | ho
    · rw [if_pos he, he.neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.2 ho), ho.neg_one_pow]; ring
  have hodd : ∑ i ∈ range n, coeff (2 * i + 1) Sser * coeff (2 * n - (2 * i + 1)) Sser = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hS (2 * i + 1), if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨i, rfl⟩),
      zero_mul]
  rw [hodd, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hS, hS, if_pos ⟨i, by ring⟩, if_pos ⟨n - i, by omega⟩, cat_eq_catalan, cat_eq_catalan,
    show 2 * n - 2 * i = 2 * (n - i) by omega]
  ring

/-- **236(a)**: `a_{0,1}(2n+1) = 4^n C_n`. -/
theorem a01 (n : ℕ) : (aS 0 1 (2 * n + 1) : ℚ) = 4 ^ n * cat n := by rw [a01_eq_H, shapiro]

/-- **236(e)**: `ā_{0,0}(2n) = 2·4^n C_n - C_{2n+1}`. -/
theorem aB00 (n : ℕ) : (aB 0 0 (2 * n) : ℚ) = 2 * 4 ^ n * cat n - cat (2 * n + 1) := by
  rw [aB00_even, shapiro]; ring

end Slit236
