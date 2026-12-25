import LeanProofs.GuyB11.ThreePrime

/-!
# Guy B11, ledger L23 and L24 (Codex round 8, Theorem I)

A three-prime solution with prime-power gcd and one increase equal to one,
`x = p^a q`, `y = p^d s^γ` (`a > d`, distinct primes), is a Mersenne pair when `s > q` (L23) or
`γ ≤ 2` (L24); for any `γ` an exception needs `W = σ(s^γ)/p^(a-d) ≥ q + 2` (`thmI_exception`).

The proof follows the source: with `P = p^(a-d)`, `w = p^g`, `g = gcd(a+1, d+1)`, the reduced
fractions `D = (p^(d+1)-1)/(w-1)`, `F = (p^(a+1)-1)/(w-1) = P D + f` turn the equation into
`P q (q+1) F = S E D` (`S = s^γ`, `E = σ(S)`); then `P ∣ E`, `W = E/P ≥ q + 1`, `q ∤ W` (from
`three_primes_bound`, in place of the source's `15/4`), `D = q C`, `(q+1) F = S W C`;
`s > q` forces `W = q + 1`; `W = q + 1` forces `C = 1` and then `γ = 1`
(`gamma_one_of_W`), by lifting the exponent (`lte_dvd`, from Mathlib's `Nat.multiplicity_pow_sub_pow`
and `Nat.multiplicity_pow_two_sub_pow`); the case `γ = 2`, `s < q`, `W ≥ q + 2` is `gamma2_core`.
`γ = 1` is then ledger L1 (`L1_converse`).
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- `σ(s^γ) ≡ γ + 1 (mod 2)` for odd `s`. -/
theorem sigma_pow_mod_two {s γ : ℕ} (hs : s % 2 = 1) (hsp : s.Prime) :
    σ 1 (s ^ γ) % 2 = (γ + 1) % 2 := by
  rw [sigma_one_apply_prime_pow hsp, Finset.sum_nat_mod]
  have : ∀ i ∈ Finset.range (γ + 1), s ^ i % 2 = 1 := fun i _ => by
    rw [Nat.pow_mod, hs, one_pow]; rfl
  rw [Finset.sum_congr rfl this]
  simp

/-- Lifting the exponent, the consequence used in Theorem I: if `p^α ∣ σ(s^γ)` and `p ∣ s - 1`
(with `4 ∣ s - 1` when `p = 2`) then `p^α ∣ γ + 1`. -/
theorem lte_dvd {p s α γ : ℕ} (hp : p.Prime) (hsp : s.Prime)
    (hcase : (p ≠ 2 ∧ p ∣ s - 1) ∨ (p = 2 ∧ 4 ∣ s - 1)) (hd : p ^ α ∣ σ 1 (s ^ γ)) :
    p ^ α ∣ γ + 1 := by
  have hs2 := hsp.two_le
  have hE := sigma_pow_mul s γ hsp
  set E := σ 1 (s ^ γ)
  have hE0 : E ≠ 0 := (sigma_pos_iff.2 (pow_pos hsp.pos γ)).ne'
  have hs1 : s - 1 ≠ 0 := by omega
  have hmul : s ^ (γ + 1) - 1 = E * (s - 1) := by omega
  have hn0 : s ^ (γ + 1) - 1 ≠ 0 := by rw [hmul]; exact mul_ne_zero hE0 hs1
  have hfac : (s ^ (γ + 1) - 1).factorization p = E.factorization p + (s - 1).factorization p := by
    rw [hmul, Nat.factorization_mul hE0 hs1, Finsupp.add_apply]
  have hα : α ≤ E.factorization p := (hp.pow_dvd_iff_le_factorization hE0).1 hd
  rw [hp.pow_dvd_iff_le_factorization (by omega)]
  have hps : ¬ p ∣ s := by
    intro h
    have h1 : p ∣ s - 1 := by
      rcases hcase with ⟨_, h'⟩ | ⟨rfl, h'⟩
      · exact h'
      · exact (by norm_num : (2 : ℕ) ∣ 4).trans h'
    have := (Nat.dvd_sub h h1)
    rw [show s - (s - 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  rcases hcase with ⟨hp2, hdvd⟩ | ⟨rfl, hdvd⟩
  · have := Fact.mk hp
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have := Nat.multiplicity_pow_sub_pow hodd (x := s) (y := 1) (by omega)
      (by simpa using hdvd) hps (n := γ + 1) (by omega)
    rw [one_pow, Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp,
      Nat.multiplicity_eq_factorization hp] at this
    omega
  · rcases Nat.even_or_odd (γ + 1) with hev | hod
    · have hs2' : ¬ 2 ∣ s := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hsp).1 h
        subst this; omega
      have := Nat.multiplicity_pow_two_sub_pow (x := s) (y := 1) (by omega)
        (by have : (2 : ℕ) ∣ 4 := by norm_num
            exact (by simpa using this.trans hdvd)) hs2' (n := γ + 1) (by omega) hev
      rw [one_pow, Nat.multiplicity_eq_factorization Nat.prime_two,
        Nat.multiplicity_eq_factorization Nat.prime_two, Nat.multiplicity_eq_factorization Nat.prime_two,
        Nat.multiplicity_eq_factorization Nat.prime_two] at this
      have h1 : (s + 1).factorization 2 = 1 := by
        have h4 : (s + 1) % 4 = 2 := by omega
        obtain ⟨t, ht⟩ : ∃ t, s + 1 = 2 * t ∧ t % 2 = 1 := ⟨(s + 1) / 2, by omega, by omega⟩
        rw [ht.1, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (by omega)]
      omega
    · have hodd : s % 2 = 1 := by omega
      have hm := sigma_pow_mod_two (γ := γ) hodd hsp
      have hEodd : E % 2 = 1 := by rw [hm]; exact Nat.odd_iff.1 hod
      have : E.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      omega

/-- Theorem I, case `γ = 2`, `s < q`, `W ≥ q + 2`: impossible (Codex round 8, last paragraph). -/
theorem gamma2_core {s q P C f W F : ℕ} (hs : s.Prime) (hqs : s + 1 ≤ q) (hP : 2 ≤ P)
    (hf1 : 1 ≤ f) (hfP : f < P) (hC : 1 ≤ C) (hF : F = P * q * C + f)
    (h3 : (q + 1) * F = s ^ 2 * W * C) (hE : s ^ 2 + s + 1 = P * W) (hW : q + 2 ≤ W) : False := by
  have hs2 := hs.two_le
  -- (I1): C S E = C P^2 q (q+1) + P (q+1) f
  have I1 : C * (s ^ 2 * (s ^ 2 + s + 1)) = C * P ^ 2 * q * (q + 1) + P * (q + 1) * f := by
    have e1 := congrArg (P * ·) h3
    have e2 := congrArg (· * (s ^ 2 * C)) hE
    rw [hF] at e1
    nlinarith [e1, e2]
  -- P < s
  have hPs : P < s := by
    by_contra hc; push Not at hc
    have h1 : s ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hc 2
    have h2 : (s + 1) * (s + 2) ≤ q * (q + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3' : C * s ^ 2 * ((s + 1) * (s + 2)) ≤ C * P ^ 2 * (q * (q + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    have : 0 < P * (q + 1) * f := by positivity
    nlinarith [Nat.zero_le (C * s ^ 3), Nat.zero_le (C * s ^ 2)]
  -- (I2): C V^2 + 4 P (q+1) f = C (M^2 + 3 s^2 + P^2), V = P (2q+1), M = 2 s^2 + s
  have I2 : C * (P * (2 * q + 1)) ^ 2 + 4 * (P * (q + 1) * f) =
      C * ((2 * s ^ 2 + s) ^ 2 + 3 * s ^ 2 + P ^ 2) := by nlinarith [I1]
  have hVM : P * (2 * q + 1) ≤ 2 * s ^ 2 + s := by
    by_contra hc; push Not at hc
    have h1 : (2 * s ^ 2 + s + 1) ^ 2 ≤ (P * (2 * q + 1)) ^ 2 := Nat.pow_le_pow_left hc 2
    have h2 : P ^ 2 < s ^ 2 := Nat.pow_lt_pow_left hPs (by norm_num)
    have h3' : C * (2 * s ^ 2 + s + 1) ^ 2 ≤ C * (P * (2 * q + 1)) ^ 2 := Nat.mul_le_mul_left _ h1
    nlinarith
  have hSE : s ^ 2 * (s ^ 2 + s + 1) < P ^ 2 * (q + 1) ^ 2 := by
    have h1 : P * (q + 1) * f < C * P ^ 2 * (q + 1) := by
      have : f < C * P := lt_of_lt_of_le hfP (Nat.le_mul_of_pos_left P (by omega))
      calc P * (q + 1) * f < P * (q + 1) * (C * P) :=
            Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = _ := by ring
    have : C * (s ^ 2 * (s ^ 2 + s + 1)) < C * (P ^ 2 * (q + 1) ^ 2) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  have hVP : 2 * s ^ 2 + s < 2 * P * (q + 1) := by
    by_contra hc; push Not at hc
    have := Nat.pow_le_pow_left hc 2
    nlinarith
  have hVP2 : 2 * P * (q + 1) < 2 * s ^ 2 + 2 * s := by linarith
  -- s does not divide q + 1
  have hsq : ¬ s ∣ q + 1 := by
    rintro ⟨t, ht⟩
    rw [ht] at hVP hVP2
    have a1 : s * (2 * s + 1) < s * (2 * (P * t)) := by linarith
    have a2 : s * (2 * (P * t)) < s * (2 * s + 2) := by linarith
    have b1 := Nat.lt_of_mul_lt_mul_left a1
    have b2 := Nat.lt_of_mul_lt_mul_left a2
    omega
  have cop : (s ^ 2).Coprime (q + 1) := ((Nat.Prime.coprime_iff_not_dvd hs).2 hsq).pow_left 2
  obtain ⟨t, ht⟩ : s ^ 2 ∣ F := cop.dvd_of_dvd_mul_left ⟨W * C, by rw [h3]; ring⟩
  have h4 : (q + 1) * t = W * C := by
    have : s ^ 2 * ((q + 1) * t) = s ^ 2 * (W * C) := by rw [← mul_assoc, mul_comm (s ^ 2), ← mul_assoc, mul_assoc, ← ht, h3]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have ht1 : C + 1 ≤ t := by
    by_contra hc; push Not at hc
    have a1 : (q + 1) * t ≤ (q + 1) * C := Nat.mul_le_mul_left _ (by omega)
    have a2 : (q + 2) * C ≤ W * C := Nat.mul_le_mul_right _ hW
    have a3 : (q + 1) * C < (q + 2) * C := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    linarith
  have hWS : W ^ 2 * s ^ 2 < (s ^ 2 + s + 1) * (q + 1) ^ 2 := by
    have h1 : (s ^ 2 + s + 1) * (s ^ 2 * (s ^ 2 + s + 1)) <
        (s ^ 2 + s + 1) * (P ^ 2 * (q + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hSE (by positivity)
    have : P ^ 2 * (W ^ 2 * s ^ 2) < P ^ 2 * ((s ^ 2 + s + 1) * (q + 1) ^ 2) := by
      calc P ^ 2 * (W ^ 2 * s ^ 2) = (s ^ 2 + s + 1) * (s ^ 2 * (s ^ 2 + s + 1)) := by
            rw [hE]; ring
        _ < (s ^ 2 + s + 1) * (P ^ 2 * (q + 1) ^ 2) := h1
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hCt : ((q + 1) * (C + 1)) ^ 2 ≤ (W * C) ^ 2 := by
    rw [← h4]; exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht1) 2
  have hC2 : (C + 1) ^ 2 * s ^ 2 < (s ^ 2 + s + 1) * C ^ 2 := by
    have : (q + 1) ^ 2 * ((C + 1) ^ 2 * s ^ 2) < (q + 1) ^ 2 * ((s ^ 2 + s + 1) * C ^ 2) := by
      have h5 : C ^ 2 * (W ^ 2 * s ^ 2) < C ^ 2 * ((s ^ 2 + s + 1) * (q + 1) ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hWS (by positivity)
      calc (q + 1) ^ 2 * ((C + 1) ^ 2 * s ^ 2) = ((q + 1) * (C + 1)) ^ 2 * s ^ 2 := by ring
        _ ≤ (W * C) ^ 2 * s ^ 2 := Nat.mul_le_mul_right _ hCt
        _ = C ^ 2 * (W ^ 2 * s ^ 2) := by ring
        _ < C ^ 2 * ((s ^ 2 + s + 1) * (q + 1) ^ 2) := h5
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hC3 : 2 * s ^ 2 < (s + 1) * C := by
    have : C * (2 * s ^ 2) < C * ((s + 1) * C) := by linarith only [hC2, Nat.zero_le (s ^ 2)]
    exact Nat.lt_of_mul_lt_mul_left this
  have hC4 : 2 * s - 1 ≤ C := by
    by_contra hc; push Not at hc
    have : (s + 1) * C ≤ (s + 1) * (2 * s - 2) := Nat.mul_le_mul_left _ (by omega)
    have e : (s + 1) * (2 * s - 2) + 2 = 2 * s ^ 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
      simp only [show 2 * (r + 2) - 2 = 2 * r + 2 by omega]; ring
    omega
  -- 4 P (q+1) f < 3 s^2 C
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 3 := ⟨s - 3, by omega⟩
  have hf' : f ≤ r + 1 := by omega
  have hPq : P * (q + 1) ≤ r ^ 2 + 7 * r + 11 := by linarith only [hVP2]
  have hfin : 4 * (P * (q + 1) * f) < 3 * (r + 3) ^ 2 * C := by
    have a1 : P * (q + 1) * f ≤ (r ^ 2 + 7 * r + 11) * (r + 1) := Nat.mul_le_mul hPq hf'
    have a2 : 2 * r + 5 ≤ C := by omega
    have a3 : 3 * (r + 3) ^ 2 * (2 * r + 5) ≤ 3 * (r + 3) ^ 2 * C := Nat.mul_le_mul_left _ a2
    linarith only [a1, a3, Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 2), Nat.zero_le r]
  have : (2 * (r + 3) ^ 2 + (r + 3)) ^ 2 < (P * (2 * q + 1)) ^ 2 := by
    have : C * (2 * (r + 3) ^ 2 + (r + 3)) ^ 2 < C * (P * (2 * q + 1)) ^ 2 := by
      have : 0 < C * P ^ 2 := by positivity
      linarith only [I2, hfin, this]
    exact Nat.lt_of_mul_lt_mul_left this
  have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 this
  omega

/-- `reduced` with the exponent `g = gcd(hi+1, lo+1)` exposed. -/
theorem reduced_g {p lo hi : ℕ} (hp : 1 < p) :
    ∃ g E D, 1 ≤ g ∧ g ∣ hi + 1 ∧ g ∣ lo + 1 ∧ p ^ (hi + 1) - 1 = (p ^ g - 1) * E ∧
      p ^ (lo + 1) - 1 = (p ^ g - 1) * D ∧ E.Coprime D ∧ p.Coprime D := by
  set g := Nat.gcd (hi + 1) (lo + 1)
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (by simp [g, Nat.gcd_eq_zero_iff])
  have hX : 1 ≤ p ^ g - 1 := by
    have : p ≤ p ^ g := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ g := Nat.pow_le_pow_right (by omega) hg
    omega
  obtain ⟨E, hE⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff hp).2 (Nat.gcd_dvd_left (hi + 1) (lo + 1))
  obtain ⟨D, hD⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff hp).2 (Nat.gcd_dvd_right (hi + 1) (lo + 1))
  refine ⟨g, E, D, hg, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _, hE, hD, ?_, ?_⟩
  · have h := Nat.pow_sub_one_gcd_pow_sub_one p (hi + 1) (lo + 1)
    rw [hE, hD, Nat.gcd_mul_left] at h
    have : (p ^ g - 1) * Nat.gcd E D = (p ^ g - 1) * 1 := by rw [h, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · exact (coprime_self_pow_sub_one (n := lo + 1) hp (by omega)).coprime_dvd_right
      ⟨p ^ g - 1, by rw [hD, mul_comm]⟩

theorem pow_ge_add_three {s : ℕ} (hs : 3 ≤ s) : ∀ n, n + 3 ≤ s ^ (n + 1)
  | 0 => by simpa using hs
  | n + 1 => by
    have ih := pow_ge_add_three hs n
    rw [pow_succ]
    nlinarith

/-- Theorem I, the step `W = q + 1 ⇒ γ = 1` (after `C = 1`). -/
theorem gamma_one_of_W {p s q γ α g f P : ℕ} (hp : p.Prime) (hsp : s.Prime) (hq : 2 ≤ q)
    (hγ : 1 ≤ γ) (hα : 1 ≤ α) (hP : P = p ^ α) (hg : 1 ≤ g) (hgα : g ∣ α)
    (hXf : (p ^ g - 1) * f + 1 = P) (hE1 : σ 1 (s ^ γ) = P * (q + 1))
    (hS1 : s ^ γ = P * q + f) : γ = 1 := by
  by_contra hne
  obtain ⟨j, rfl⟩ : ∃ j, γ = j + 2 := ⟨γ - 2, by omega⟩
  have hs2 := hsp.two_le
  have hpg : p ≤ p ^ g := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ g := Nat.pow_le_pow_right hp.pos hg
  have hp2 := hp.two_le
  -- E = σ(s^(j+1)) + s^(j+2), and σ(s^(j+1)) ≥ 1 + s
  have hsplit : σ 1 (s ^ (j + 2)) = σ 1 (s ^ (j + 1)) + s ^ (j + 2) := by
    rw [sigma_one_apply_prime_pow hsp, sigma_one_apply_prime_pow hsp, sum_range_succ]
  have hlow : 1 + s ≤ σ 1 (s ^ (j + 1)) := by
    rw [sigma_one_apply_prime_pow hsp]
    calc 1 + s = ∑ i ∈ range 2, s ^ i := by simp [sum_range_succ]
      _ ≤ ∑ i ∈ range (j + 1 + 1), s ^ i :=
        sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have hEs := sigma_pow_mul s (j + 2) hsp
  have hPq : P * (q + 1) = P * q + P := by ring
  have hP2 : 2 ≤ P := by
    rw [hP]; calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ α := Nat.pow_le_pow_right hp.pos hα
  have hfpos : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, mul_zero] at hXf; omega
    · exact h
  have hf1 : f + s + 1 ≤ P := by omega
  -- s (P - f) + 1 = P (q + 1)
  have hkey : s * (P - f) + 1 = P * (q + 1) := by
    have h1 : σ 1 (s ^ (j + 2)) = s ^ (j + 2) + (P - f) := by omega
    rw [h1, pow_succ s (j + 2)] at hEs
    rw [← hE1, h1]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hEs
    linarith
  have hsq : q + 2 ≤ s := by
    by_contra hc; push Not at hc
    have : s * (P - f) ≤ (q + 1) * (P - 1) := Nat.mul_le_mul (by omega) (by omega)
    have : (q + 1) * (P - 1) + q + 1 = P * (q + 1) := by
      obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    omega
  set w := p ^ g with hw
  rcases (show p ^ g - 1 = 1 ∨ 2 ≤ p ^ g - 1 by omega) with hX | hX
  · rw [hX, one_mul] at hXf; omega
  · -- `w ∣ P` and `w ∣ s - 1`
    obtain ⟨k, hk⟩ : w ∣ P := by
      rw [hP]; exact Nat.pow_dvd_pow p (Nat.le_of_dvd (by omega) hgα)
    have hwz : (w : ℤ) ∣ (s : ℤ) - 1 := by
      refine ⟨s * (k - f) + k * (s - q - 1), ?_⟩
      have h1 : ((w : ℤ) - 1) * f + 1 = P := by
        have : ((p ^ g - 1 : ℕ) : ℤ) = (w : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; simp [hw]
        rw [← this]; exact_mod_cast hXf
      have h2 : (s : ℤ) * ((P : ℤ) - f) + 1 = P * (q + 1) := by
        have : ((P - f : ℕ) : ℤ) = (P : ℤ) - f := Nat.cast_sub (by omega)
        rw [← this]; exact_mod_cast hkey
      have hkz : (P : ℤ) = w * k := by exact_mod_cast hk
      linear_combination (s : ℤ) * h1 - h2 + (2 * (s : ℤ) - q - 1) * hkz
    have hws : w ∣ s - 1 := by
      have := hwz
      rw [show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) by rw [Nat.cast_sub (by omega)]; simp] at this
      exact Int.natCast_dvd_natCast.1 this
    have hcase : (p ≠ 2 ∧ p ∣ s - 1) ∨ (p = 2 ∧ 4 ∣ s - 1) := by
      by_cases h2 : p = 2
      · right; refine ⟨h2, ?_⟩
        subst h2
        have hg2 : 2 ≤ g := by
          by_contra hc
          have : g = 1 := by omega
          rw [this] at hX; norm_num at hX
        exact (Nat.pow_dvd_pow 2 hg2).trans hws
      · left; exact ⟨h2, (dvd_pow_self p (by omega)).trans hws⟩
    have hPd : P ∣ σ 1 (s ^ (j + 2)) := ⟨q + 1, hE1⟩
    rw [hP] at hPd
    have hle := Nat.le_of_dvd (by omega) (lte_dvd hp hsp hcase hPd)
    rw [← hP] at hle
    have hpow := pow_ge_add_three (by omega : 3 ≤ s) j
    have hS : (j + 3) * (q + 2) ≤ s ^ (j + 2) := by
      rw [pow_succ]
      exact Nat.mul_le_mul hpow hsq
    have h5 : P * (q + 1) ≤ (j + 3) * (q + 1) := Nat.mul_le_mul_right _ hle
    have h6 : (j + 3) * (q + 1) < (j + 3) * (q + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h7 : s ^ (j + 2) < σ 1 (s ^ (j + 2)) := by rw [hsplit]; omega
    omega

/-- Theorem I, the structure: `W = σ(s^γ)/p^(a-d)` is an integer `≥ q + 1`, equal to `q + 1` when
`q < s`; `W = q + 1` forces `γ = 1`; and `γ = 2`, `s < q`, `W ≥ q + 2` is impossible. -/
theorem thmI_struct {p q s a d γ : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (hpq : p ≠ q)
    (hps : p ≠ s) (hqs : q ≠ s) (hda : d < a) (hγ : 1 ≤ γ)
    (h : A (p ^ a * q) = A (p ^ d * s ^ γ)) :
    ∃ W, σ 1 (s ^ γ) = p ^ (a - d) * W ∧ q + 1 ≤ W ∧ (q < s → W = q + 1) ∧
      (W = q + 1 → γ = 1) ∧ (γ = 2 → s < q → q + 2 ≤ W → False) := by
  obtain ⟨α, rfl⟩ : ∃ α, a = d + α := ⟨a - d, by omega⟩
  have hα : 1 ≤ α := by omega
  rw [show d + α - d = α by omega]
  have cpq : (p ^ (d + α)).Coprime q := ((Nat.coprime_primes hp hq).2 hpq).pow_left _
  have cps : (p ^ d).Coprime (s ^ γ) := ((Nat.coprime_primes hp hs).2 hps).pow _ _
  rw [A_mul_of_coprime cpq, A_mul_of_coprime cps] at h
  simp only [A, sigma_prime _ hq] at h
  have hTa := sigma_pow_mul p (d + α) hp
  have hTd := sigma_pow_mul p d hp
  have hEs := sigma_pow_mul s γ hs
  rw [pow_succ] at hEs
  generalize hSa : σ 1 (p ^ (d + α)) = Sa at h hTa
  generalize hSd : σ 1 (p ^ d) = Sd at h hTd
  generalize hEdef : σ 1 (s ^ γ) = E at h hEs
  generalize hSdef : s ^ γ = S at h hEs
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hs2 := hs.two_le
  have hP2 : 2 ≤ p ^ α := le_trans hp2 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ α := Nat.pow_le_pow_right hp.pos hα)
  obtain ⟨g, F, D, hg1, hga, hgd, hF', hD', cFD, cpD⟩ :=
    reduced_g (p := p) (lo := d) (hi := d + α) hp.one_lt
  have hgα : g ∣ α := by
    have := Nat.dvd_sub hga hgd
    rwa [show d + α + 1 - (d + 1) = α by omega] at this
  obtain ⟨f, hf⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff hp.one_lt).2 hgα
  have hX1 : 1 ≤ p ^ g - 1 := by
    have : p ≤ p ^ g := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ g := Nat.pow_le_pow_right hp.pos hg1
    omega
  have hXf : (p ^ g - 1) * f + 1 = p ^ α := by omega
  have hpd1 : 2 ≤ p ^ (d + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hXD : (p ^ g - 1) * D + 1 = p ^ (d + 1) := by omega
  have hpa1 : p ^ (d + α + 1) = p ^ α * p ^ (d + 1) := by rw [← pow_add]; ring_nf
  have hXF : (p ^ g - 1) * F + 1 = p ^ α * p ^ (d + 1) := by
    have : 1 ≤ p ^ (d + α + 1) := Nat.one_le_pow _ _ hp.pos
    omega
  have hSaX : Sa * (p - 1) = (p ^ g - 1) * F := by omega
  have hSdX : Sd * (p - 1) = (p ^ g - 1) * D := by omega
  have hpdα : p ^ (d + α) = p ^ d * p ^ α := pow_add p d α
  generalize hXdef : p ^ g - 1 = X at hX1 hXf hXD hXF hSaX hSdX
  generalize hPdef : p ^ α = P at hP2 hXf hXF hpdα
  have hFeq : F = P * D + f := by
    have e1 := congrArg (P * ·) hXD
    have : X * F = X * (P * D + f) := by linarith only [e1, hXF, hXf]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, mul_zero] at hXf; omega
    · exact h0
  have hfP : f < P := by
    have : f ≤ X * f := Nat.le_mul_of_pos_left f (by omega)
    omega
  -- (*) P q (q+1) F = S E D
  have hstar : P * q * (q + 1) * F = S * E * D := by
    rw [hpdα] at h
    have h1 : P * Sa * (q * (q + 1)) = Sd * (S * E) := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos d)
      linarith only [h]
    have h2 : X * (P * q * (q + 1) * F) = X * (S * E * D) := by
      calc X * (P * q * (q + 1) * F) = P * q * (q + 1) * (X * F) := by ring
        _ = P * q * (q + 1) * (Sa * (p - 1)) := by rw [hSaX]
        _ = (P * Sa * (q * (q + 1))) * (p - 1) := by ring
        _ = (Sd * (S * E)) * (p - 1) := by rw [h1]
        _ = S * E * (Sd * (p - 1)) := by ring
        _ = S * E * (X * D) := by rw [hSdX]
        _ = X * (S * E * D) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h2
  -- P ∣ E
  have cps1 : p.Coprime s := (Nat.coprime_primes hp hs).2 hps
  have cPS : P.Coprime S := by rw [← hPdef, ← hSdef]; exact cps1.pow _ _
  have cPD : P.Coprime D := by rw [← hPdef]; exact cpD.pow_left α
  obtain ⟨W, hW⟩ : P ∣ E := by
    have : P ∣ S * E * D := ⟨q * (q + 1) * F, by rw [← hstar]; ring⟩
    exact cPS.dvd_of_dvd_mul_left (cPD.dvd_of_dvd_mul_right this)
  have hss : q * (q + 1) * F = S * W * D := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P)
    calc P * (q * (q + 1) * F) = P * q * (q + 1) * F := by ring
      _ = S * E * D := hstar
      _ = P * (S * W * D) := by rw [hW]; ring
  have hDq : D ∣ q * (q + 1) := by
    have e : P * (q * (q + 1)) * F = D * (S * E) := by
      calc P * (q * (q + 1)) * F = P * q * (q + 1) * F := by ring
        _ = S * E * D := hstar
        _ = D * (S * E) := by ring
    have : D ∣ P * (q * (q + 1)) * F := ⟨S * E, e⟩
    exact cPD.symm.dvd_of_dvd_mul_left (cFD.symm.dvd_of_dvd_mul_right this)
  -- size facts
  have hS2 : 2 ≤ S := by
    rw [← hSdef]; exact le_trans hs2 (Nat.le_self_pow (by omega) s)
  have hSE : S < E := by
    by_contra hc; push Not at hc
    have : E * (s - 1) ≤ S * (s - 1) := Nat.mul_le_mul_right _ hc
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hEs this
    linarith only [hEs, this, hS2]
  have hD1 : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, mul_zero] at hXD; omega
    · exact h0
  have hPD : P * D < F := by omega
  have Kid : q * (q + 1) * F * E = S * W ^ 2 * D * P := by
    rw [hss, hW]; ring
  have hW1 : q + 1 ≤ W := by
    by_contra hc; push Not at hc
    have h1 : P * D * S < F * E := Nat.mul_lt_mul'' hPD hSE
    have h2 : q * (q + 1) * (P * D * S) < q * (q + 1) * (F * E) :=
      Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    have h3 : W ^ 2 ≤ q * (q + 1) := by
      have := Nat.pow_le_pow_left (show W ≤ q by omega) 2
      nlinarith only [this, Nat.zero_le q]
    have h4 : (P * D * S) * (q * (q + 1)) < (P * D * S) * W ^ 2 := by
      calc (P * D * S) * (q * (q + 1)) = q * (q + 1) * (P * D * S) := by ring
        _ < q * (q + 1) * (F * E) := h2
        _ = q * (q + 1) * F * E := by ring
        _ = (P * D * S) * W ^ 2 := by rw [Kid]; ring
    have := Nat.lt_of_mul_lt_mul_left h4
    omega
  -- q ∤ W
  have hb : p * q * s < 4 * ((p - 1) * (q - 1) * (s - 1)) := by
    have hc3 : ({p, q, s} : Finset ℕ).card = 3 := Finset.card_eq_three.2 ⟨p, q, s, hpq, hps, hqs, rfl⟩
    have := three_primes_bound (S := {p, q, s}) (by simp [hp, hq, hs]) hc3
    rw [prod_insert (by simp [hpq, hps]), prod_insert (by simp [hqs]), prod_singleton,
      prod_insert (by simp [hpq, hps]), prod_insert (by simp [hqs]), prod_singleton] at this
    linarith
  have iF : F * (p - 1) < p * P * D := by
    have hY : p - 1 ≤ X * D := by
      have : p ≤ p ^ (d + 1) := Nat.le_self_pow (by omega) p
      omega
    have e1 : X * F = P * (X * D) + (P - 1) := by
      have e2 := congrArg (P * ·) hXD
      have e3 : P * (X * D + 1) = P * (X * D) + P := by ring
      rw [e3] at e2
      omega
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hY e1 ⊢
    have : X * (F * p') < X * ((p' + 1) * (P' + 1) * D) := by
      have h1 : P' * p' ≤ P' * (X * D) := Nat.mul_le_mul_left _ hY
      have h2 : 1 ≤ X * D := by omega
      rw [show X * (F * p') = (X * F) * p' by ring,
        show X * ((p' + 1) * (P' + 1) * D) = (p' + 1) * (P' + 1) * (X * D) by ring, e1]
      generalize X * D = Y at h1 h2 hY ⊢
      have k : P' * p' < (P' + 1) * Y := by linarith only [h1, h2]
      calc ((P' + 1) * Y + P') * p' = (P' + 1) * Y * p' + P' * p' := by ring
        _ < (P' + 1) * Y * p' + (P' + 1) * Y := by omega
        _ = (p' + 1) * (P' + 1) * Y := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have iE : E * (s - 1) < s * S := by rw [mul_comm s S]; omega
  have hqW : ¬ q ∣ W := by
    rintro ⟨t, ht⟩
    have ht2 : 2 ≤ t := by
      by_contra hc; push Not at hc
      have : q * t ≤ q * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have m1 : q * (q + 1) * (q - 1) < q * q * q := by
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith only [Nat.zero_le q']
    have hp1 : 0 < p - 1 := by omega
    have hs1 : 0 < s - 1 := by omega
    have m := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' m1 iF) iE
    have eL : q * (q + 1) * (q - 1) * (F * (p - 1)) * (E * (s - 1)) =
        (S * D * P) * (W ^ 2 * ((p - 1) * (q - 1) * (s - 1))) := by
      calc _ = (q * (q + 1) * F * E) * ((p - 1) * (q - 1) * (s - 1)) := by ring
        _ = (S * W ^ 2 * D * P) * ((p - 1) * (q - 1) * (s - 1)) := by rw [Kid]
        _ = _ := by ring
    have eR : q * q * q * (p * P * D) * (s * S) = (S * D * P) * (q ^ 2 * (p * q * s)) := by ring
    rw [eL, eR] at m
    have m' := Nat.lt_of_mul_lt_mul_left m
    have hW2 : 4 * q ^ 2 ≤ W ^ 2 := by
      rw [ht, mul_pow]
      have : 4 ≤ t ^ 2 := by nlinarith only [ht2]
      nlinarith only [this, Nat.zero_le (q ^ 2)]
    have m'' : q ^ 2 * (4 * ((p - 1) * (q - 1) * (s - 1))) < q ^ 2 * (p * q * s) := by
      have := Nat.mul_le_mul_right ((p - 1) * (q - 1) * (s - 1)) hW2
      linarith only [this, m']
    have := Nat.lt_of_mul_lt_mul_left m''
    omega
  -- q ∣ D, D = q C
  obtain ⟨C, hDC⟩ : q ∣ D := by
    have h1 : q ∣ S * W * D := ⟨(q + 1) * F, by rw [← hss]; ring⟩
    rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
      · rw [← hSdef] at h3
        exact absurd ((Nat.prime_dvd_prime_iff_eq hq hs).1 (hq.dvd_of_dvd_pow h3)) hqs
      · exact absurd h3 hqW
    · exact h2
  have hC1 : 1 ≤ C := by
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · rw [h0, mul_zero] at hDC; omega
    · exact h0
  have h3 : (q + 1) * F = S * W * C := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
    calc q * ((q + 1) * F) = q * (q + 1) * F := by ring
      _ = S * W * D := hss
      _ = q * (S * W * C) := by rw [hDC]; ring
  have hF2 : F = P * q * C + f := by rw [hFeq, hDC]; ring
  refine ⟨W, hW, hW1, ?_, ?_, ?_⟩
  · -- s > q forces W = q + 1
    intro hlt
    have a1 : q * F < (q + 1) * (P * D) := by
      have : f < P * C := lt_of_lt_of_le hfP (Nat.le_mul_of_pos_right P hC1)
      have : q * f < q * (P * C) := Nat.mul_lt_mul_of_pos_left this (by omega)
      rw [hF2, hDC]; linarith only [this]
    have a2 : q * E < (q + 1) * S := by
      have b1 : q * (E * (s - 1)) < q * (s * S) := Nat.mul_lt_mul_of_pos_left iE (by omega)
      have b2 : q * s ≤ (q + 1) * (s - 1) := by
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; nlinarith only [hlt]
      have b3 : (q * E) * (s - 1) < ((q + 1) * S) * (s - 1) := by
        have := Nat.mul_le_mul_right S b2
        nlinarith only [b1, this]
      exact Nat.lt_of_mul_lt_mul_right b3
    have m := Nat.mul_lt_mul'' a1 a2
    have m2 : q * (q + 1) * (q * F * (q * E)) < q * (q + 1) * ((q + 1) * (P * D) * ((q + 1) * S)) :=
      Nat.mul_lt_mul_of_pos_left m (by positivity)
    have eL : q * (q + 1) * (q * F * (q * E)) = (S * D * P) * (q ^ 2 * W ^ 2) := by
      calc _ = q ^ 2 * (q * (q + 1) * F * E) := by ring
        _ = q ^ 2 * (S * W ^ 2 * D * P) := by rw [Kid]
        _ = _ := by ring
    have eR : q * (q + 1) * ((q + 1) * (P * D) * ((q + 1) * S)) =
        (S * D * P) * (q * (q + 1) ^ 3) := by ring
    rw [eL, eR] at m2
    have m3 := Nat.lt_of_mul_lt_mul_left m2
    by_contra hne
    have hW2 : q + 2 ≤ W := by omega
    have : q ^ 2 * (q + 2) ^ 2 ≤ q ^ 2 * W ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW2 2)
    have h5 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
    have h6 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    nlinarith only [m3, this, h5, h6, hq2]
  · -- W = q + 1 forces γ = 1
    intro hWq
    rw [hWq] at h3 hW
    have hFS : F = S * C := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1)
      rw [h3]; ring
    have cCF : C.Coprime F := Nat.Coprime.coprime_dvd_left ⟨q, by rw [hDC]; ring⟩ cFD.symm
    have hC : C = 1 := Nat.Coprime.eq_one_of_dvd cCF ⟨S, by rw [hFS]; ring⟩
    rw [hC, mul_one] at hFS hF2
    rw [← hXdef] at hXf
    exact gamma_one_of_W hp hs hq2 hγ hα hPdef.symm hg1 hgα hXf (hEdef.trans hW)
      (hSdef.trans (by rw [← hFS, hF2]))
  · -- γ = 2, s < q, W ≥ q + 2 is impossible
    intro hγ2 hsq hWq
    subst hγ2
    have hE2 : s ^ 2 + s + 1 = P * W := by
      rw [← hW, ← hEdef, sigma_one_apply_prime_pow hs]
      simp [sum_range_succ]; ring
    rw [← hSdef] at h3
    exact gamma2_core hs (by omega) hP2 hf1 hfP hC1 hF2 h3 hE2 hWq

/-- Ledger L24 (with L23 as the case `q < s`): if `s > q` or `γ ≤ 2`, the solution is a Mersenne
pair: `γ = 1`, `p = 2`, `q = 2^(d+1) - 1`, `s = 2^(a+1) - 1`. -/
theorem L24_mersenne {p q s a d γ : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (hpq : p ≠ q)
    (hps : p ≠ s) (hqs : q ≠ s) (hda : d < a) (hγ : 1 ≤ γ) (hcase : q < s ∨ γ ≤ 2)
    (h : A (p ^ a * q) = A (p ^ d * s ^ γ)) :
    γ = 1 ∧ p = 2 ∧ q = 2 ^ (d + 1) - 1 ∧ s = 2 ^ (a + 1) - 1 := by
  obtain ⟨W, -, hW1, hlt, hone, h2⟩ := thmI_struct hp hq hs hpq hps hqs hda hγ h
  have hg : γ = 1 := by
    rcases hcase with hc | hc
    · exact hone (hlt hc)
    · rcases (show γ = 1 ∨ γ = 2 by omega) with h1 | h1
      · exact h1
      · rcases lt_or_gt_of_ne hqs with h3 | h3
        · exact hone (hlt h3)
        · by_cases hWq : W = q + 1
          · exact hone hWq
          · exact (h2 h1 h3 (by omega)).elim
  subst hg
  rw [pow_one] at h
  exact ⟨rfl, L1_converse hp hq hs hpq.symm hps.symm hda h⟩

/-- Ledger L23: when `s > q` the solution is a Mersenne pair. -/
theorem L23 {p q s a d γ : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (hpq : p ≠ q)
    (hps : p ≠ s) (hda : d < a) (hγ : 1 ≤ γ) (hlt : q < s)
    (h : A (p ^ a * q) = A (p ^ d * s ^ γ)) :
    γ = 1 ∧ p = 2 ∧ q = 2 ^ (d + 1) - 1 ∧ s = 2 ^ (a + 1) - 1 :=
  L24_mersenne hp hq hs hpq hps (Nat.ne_of_lt hlt) hda hγ (Or.inl hlt) h

/-- Theorem I, the exception: a solution of this shape with `γ ≠ 1` has
`σ(s^γ) = p^(a-d) W` with `W ≥ q + 2`. -/
theorem thmI_exception {p q s a d γ : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hda : d < a) (hγ : 1 ≤ γ) (hγ1 : γ ≠ 1)
    (h : A (p ^ a * q) = A (p ^ d * s ^ γ)) :
    ∃ W, σ 1 (s ^ γ) = p ^ (a - d) * W ∧ q + 2 ≤ W := by
  obtain ⟨W, hE, hW1, -, hone, -⟩ := thmI_struct hp hq hs hpq hps hqs hda hγ h
  refine ⟨W, hE, ?_⟩
  by_contra hc
  exact hγ1 (hone (by omega))

end GuyB11
