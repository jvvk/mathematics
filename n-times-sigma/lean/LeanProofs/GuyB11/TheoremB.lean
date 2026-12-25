import LeanProofs.GuyB11.Basic

/-!
# Guy B11, ledger L18 (Fable round 5, Theorem B)

`A` is injective on `{p, q}`-numbers (`A_inj_two_primes`), so no solution has `ω(xy) ≤ 2`
(`three_le_omega`).

Proof as in the source: monotonicity of `A(p^e)` forces opposite exponent changes (Step 1); the
equation in lowest terms gives `D_q = D_p = D` and `q^δ E_q = p^ε E_p` (Step 2); then
`E_q = W p^ε`, `E_p = W q^δ` (Step 3). Step 4 is done slightly more directly than in the source:
from `E (q^g - 1) = q^(b+1) - 1` and `D (q^g - 1) = q^(d+1) - 1` one reads off
`q^δ D < E_q < q^δ (D + 1)` (and likewise for `p`), which puts `W` strictly between `D` and `D + 1`.
-/

namespace GuyB11

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Step 4 in integers. -/
theorem B_core {W D P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (h1 : Q * D < W * P)
    (h2 : W * P < Q * (D + 1)) (h3 : P * D < W * Q) (h4 : W * Q < P * (D + 1)) : False := by
  have a1 : Q * D * (P * D) < W * P * (W * Q) := Nat.mul_lt_mul'' h1 h3
  have a2 : W * P * (W * Q) < Q * (D + 1) * (P * (D + 1)) := Nat.mul_lt_mul'' h2 h4
  have hPQ : 0 < P * Q := Nat.mul_pos hP hQ
  have b1 : D * D < W * W := by
    by_contra hc; push Not at hc
    have : W * W * (P * Q) ≤ D * D * (P * Q) := Nat.mul_le_mul_right _ hc
    nlinarith
  have b2 : W * W < (D + 1) * (D + 1) := by
    by_contra hc; push Not at hc
    have : (D + 1) * (D + 1) * (P * Q) ≤ W * W * (P * Q) := Nat.mul_le_mul_right _ hc
    nlinarith
  have c1 : D < W := by nlinarith
  have c2 : W < D + 1 := by nlinarith
  omega

/-- The bounds `q^δ D < E < q^δ (D+1)` from `E X + 1 = q^δ (D X + 1)`, `X ≥ 1`, `q^δ ≥ 2`. -/
theorem E_bounds {E D X Q : ℕ} (hX : 1 ≤ X) (hQ : 2 ≤ Q) (h : E * X + 1 = Q * (D * X + 1)) :
    Q * D < E ∧ E < Q * (D + 1) := by
  constructor
  · by_contra hc; push Not at hc
    have : E * X ≤ Q * D * X := Nat.mul_le_mul_right _ hc
    nlinarith
  · by_contra hc; push Not at hc
    have : Q * (D + 1) * X ≤ E * X := Nat.mul_le_mul_right _ hc
    nlinarith

theorem coprime_self_pow_sub_one {q n : ℕ} (hq : 1 < q) (hn : 1 ≤ n) : q.Coprime (q ^ n - 1) := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  rw [Nat.coprime_comm, Nat.Coprime, ← Nat.dvd_one]
  have hd1 : Nat.gcd (q ^ n - 1) q ∣ q ^ n := (Nat.gcd_dvd_right _ _).trans (dvd_pow_self q (by omega))
  have hd2 : Nat.gcd (q ^ n - 1) q ∣ q ^ n - 1 := Nat.gcd_dvd_left _ _
  have := (Nat.dvd_sub hd1 hd2)
  rwa [Nat.sub_sub_self h1] at this

/-- The reduced fraction `(q^(hi+1) - 1)/(q^(lo+1) - 1) = E/D` with `g = gcd(lo+1, hi+1)`. -/
theorem reduced {q lo hi : ℕ} (hq : 1 < q) :
    ∃ X E D, 1 ≤ X ∧ q ^ (hi + 1) - 1 = X * E ∧ q ^ (lo + 1) - 1 = X * D ∧ E.Coprime D ∧
      q.Coprime D := by
  set g := Nat.gcd (hi + 1) (lo + 1)
  have hX : 1 ≤ q ^ g - 1 := by
    have : q ≤ q ^ g := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ g := Nat.pow_le_pow_right (by omega)
          (Nat.pos_of_ne_zero (by simp [g, Nat.gcd_eq_zero_iff]))
    omega
  obtain ⟨E, hE⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff hq).2 (Nat.gcd_dvd_left (hi + 1) (lo + 1))
  obtain ⟨D, hD⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff hq).2 (Nat.gcd_dvd_right (hi + 1) (lo + 1))
  refine ⟨q ^ g - 1, E, D, hX, hE, hD, ?_, ?_⟩
  · have h := Nat.pow_sub_one_gcd_pow_sub_one q (hi + 1) (lo + 1)
    rw [hE, hD, Nat.gcd_mul_left] at h
    have : (q ^ g - 1) * Nat.gcd E D = (q ^ g - 1) * 1 := by rw [h, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · exact (coprime_self_pow_sub_one (n := lo + 1) hq (by omega)).coprime_dvd_right ⟨q ^ g - 1, by rw [hD, mul_comm]⟩

/-- `σ(p^e) (p - 1) = p^(e+1) - 1`. -/
theorem sigma_mul_sub {p e : ℕ} (hp : p.Prime) : σ 1 (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  have := sigma_pow_mul p e hp; omega

/-- Steps 2-4: no crossing with `a < c` and `d < b`. -/
theorem no_cross {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hac : a < c)
    (hdb : d < b) : A (p ^ a) * A (q ^ b) ≠ A (p ^ c) * A (q ^ d) := by
  intro h
  obtain ⟨ε, rfl⟩ : ∃ ε, c = a + ε := ⟨c - a, by omega⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, b = d + δ := ⟨b - d, by omega⟩
  simp only [A, pow_add] at h
  -- cleared: q^δ σ(p^a) σ(q^b) = p^ε σ(p^c) σ(q^d)
  have h1 : q ^ δ * σ 1 (p ^ a) * σ 1 (q ^ (d + δ)) = p ^ ε * σ 1 (p ^ (a + ε)) * σ 1 (q ^ d) := by
    have hpos : 0 < p ^ a * q ^ d := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [pow_add, pow_add]
    linarith [h]
  obtain ⟨Xq, Eq, Dq, hXq, hEq, hDq, cEDq, cqD⟩ := reduced (q := q) (lo := d) (hi := d + δ) hq.one_lt
  obtain ⟨Xp, Ep, Dp, hXp, hEp, hDp, cEDp, cpD⟩ := reduced (q := p) (lo := a) (hi := a + ε) hp.one_lt
  have h2 : q ^ δ * Eq * Dp = p ^ ε * Ep * Dq := by
    have := congrArg (· * ((p - 1) * (q - 1))) h1
    have e1 : q ^ δ * σ 1 (p ^ a) * σ 1 (q ^ (d + δ)) * ((p - 1) * (q - 1)) =
        (Xp * Xq) * (q ^ δ * Eq * Dp) := by
      calc _ = q ^ δ * (σ 1 (p ^ a) * (p - 1)) * (σ 1 (q ^ (d + δ)) * (q - 1)) := by ring
        _ = q ^ δ * (Xp * Dp) * (Xq * Eq) := by rw [sigma_mul_sub hp, sigma_mul_sub hq, hDp, hEq]
        _ = _ := by ring
    have e2 : p ^ ε * σ 1 (p ^ (a + ε)) * σ 1 (q ^ d) * ((p - 1) * (q - 1)) =
        (Xp * Xq) * (p ^ ε * Ep * Dq) := by
      calc _ = p ^ ε * (σ 1 (p ^ (a + ε)) * (p - 1)) * (σ 1 (q ^ d) * (q - 1)) := by ring
        _ = p ^ ε * (Xp * Ep) * (Xq * Dq) := by rw [sigma_mul_sub hp, sigma_mul_sub hq, hEp, hDq]
        _ = _ := by ring
    rw [e1, e2] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) this
  -- Step 2: D_q = D_p
  have hδ : 1 ≤ δ := by omega
  have hε : 1 ≤ ε := by omega
  have cq : Dq.Coprime (q ^ δ * Eq) := Nat.Coprime.mul_right (cqD.symm.pow_right δ) cEDq.symm
  have cp : Dp.Coprime (p ^ ε * Ep) := Nat.Coprime.mul_right (cpD.symm.pow_right ε) cEDp.symm
  have d1 : Dq ∣ Dp := cq.dvd_of_dvd_mul_left ⟨p ^ ε * Ep, by rw [h2]; ring⟩
  have d2 : Dp ∣ Dq := cp.dvd_of_dvd_mul_left ⟨q ^ δ * Eq, by rw [← h2]; ring⟩
  have hD := Nat.dvd_antisymm d2 d1
  subst hD
  have hq1 : 2 ≤ q ^ (d + 1) := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
  have hD0 : 0 < Dp := by
    rcases Nat.eq_zero_or_pos Dp with h0 | h0
    · rw [h0] at hDq; omega
    · exact h0
  have h3 : q ^ δ * Eq = p ^ ε * Ep := by
    apply Nat.eq_of_mul_eq_mul_right hD0; linarith [h2]
  -- Step 3: E_q = W p^ε, E_p = W q^δ
  have cpq : (p ^ ε).Coprime (q ^ δ) := ((Nat.coprime_primes hp hq).2 hpq).pow ε δ
  obtain ⟨W, hW⟩ : p ^ ε ∣ Eq := cpq.dvd_of_dvd_mul_left ⟨Ep, by rw [← h3]⟩
  have hEp' : Ep = W * q ^ δ := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos ε)
    rw [← h3, hW]; ring
  -- Step 4
  have hQ2 : 2 ≤ q ^ δ := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
  have hP2 : 2 ≤ p ^ ε := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have bq : Eq * Xq + 1 = q ^ δ * (Dp * Xq + 1) := by
    have e1 : Xq * Eq + 1 = q ^ (d + δ + 1) := by have := Nat.one_le_pow (d + δ + 1) q hq.pos; omega
    have e2 : Xq * Dp + 1 = q ^ (d + 1) := by omega
    rw [mul_comm Eq, e1, mul_comm Dp, e2, ← pow_add]; ring_nf
  have hp1 : 2 ≤ p ^ (a + 1) := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have bp : Ep * Xp + 1 = p ^ ε * (Dp * Xp + 1) := by
    have e1 : Xp * Ep + 1 = p ^ (a + ε + 1) := by have := Nat.one_le_pow (a + ε + 1) p hp.pos; omega
    have e2 : Xp * Dp + 1 = p ^ (a + 1) := by omega
    rw [mul_comm Ep, e1, mul_comm Dp, e2, ← pow_add]; ring_nf
  obtain ⟨q1, q2⟩ := E_bounds hXq hQ2 bq
  obtain ⟨p1, p2⟩ := E_bounds hXp hP2 bp
  rw [hW, mul_comm (p ^ ε) W] at q1 q2
  rw [hEp'] at p1 p2
  exact B_core (by omega) (by omega) q1 q2 p1 p2

/-- Ledger L18: `A` is injective on `{p, q}`-numbers. -/
theorem A_inj_two_primes {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : A (p ^ a * q ^ b) = A (p ^ c * q ^ d)) : a = c ∧ b = d := by
  have cop : ∀ i j, (p ^ i).Coprime (q ^ j) := fun i j =>
    ((Nat.coprime_primes hp hq).2 hpq).pow i j
  rw [A_mul_of_coprime (cop a b), A_mul_of_coprime (cop c d)] at h
  have mp : ∀ {i j}, i < j → A (p ^ i) < A (p ^ j) := fun h => A_prime_pow_mono hp h
  have mq : ∀ {i j}, i < j → A (q ^ i) < A (q ^ j) := fun h => A_prime_pow_mono hq h
  have pos : ∀ (r e : ℕ), r.Prime → 0 < A (r ^ e) := fun r e hr => by
    simp only [A]; exact Nat.mul_pos (pow_pos hr.pos _) (sigma_pos_iff.2 (pow_pos hr.pos _))
  rcases lt_trichotomy a c with hac | rfl | hac
  · rcases lt_trichotomy d b with hdb | rfl | hdb
    · exact absurd h (no_cross hp hq hpq hac hdb)
    · exfalso
      exact absurd h (Nat.mul_lt_mul_of_pos_right (mp hac) (pos q d hq)).ne
    · exfalso
      exact absurd h (Nat.mul_lt_mul'' (mp hac) (mq hdb)).ne
  · refine ⟨rfl, ?_⟩
    have := Nat.eq_of_mul_eq_mul_left (pos p a hp) h
    exact (A_prime_pow_mono hq).injective this
  · rcases lt_trichotomy b d with hbd | rfl | hbd
    · exact absurd h.symm (no_cross hp hq hpq hac hbd)
    · exfalso
      exact absurd h (Nat.mul_lt_mul_of_pos_right (mp hac) (pos q b hq)).ne'

    · exfalso
      exact absurd h (Nat.mul_lt_mul'' (mp hac) (mq hbd)).ne'

/-- A number whose prime factors lie in `{p, q}` is `p^i q^j`. -/
theorem eq_two_prime_form {n p q : ℕ} (hn : n ≠ 0) (hpq : p ≠ q) (hS : n.primeFactors ⊆ {p, q}) :
    n = p ^ n.factorization p * q ^ n.factorization q := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Nat.prod_factorization_eq_prod_primeFactors,
    ← Finset.prod_pair (f := fun r => r ^ n.factorization r) hpq]
  apply Finset.prod_subset hS
  intro r _ hr
  have : n.factorization r = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hr
  simp [this]

/-- Any set of at most two primes lies in `{p, q}` for some distinct primes `p, q`. -/
theorem subset_pair {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hc : S.card ≤ 2) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ S ⊆ {p, q} := by
  rcases Nat.lt_or_ge S.card 2 with h | h
  · rcases Nat.lt_or_ge S.card 1 with h1 | h1
    · have : S = ∅ := Finset.card_eq_zero.1 (show S.card = 0 by omega)
      exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by norm_num, by simp [this]⟩
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
      have hp := hS p (by simp)
      by_cases h2 : p = 2
      · exact ⟨p, 3, hp, Nat.prime_three, by omega, by simp⟩
      · exact ⟨p, 2, hp, Nat.prime_two, h2, by simp⟩
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 (show S.card = 2 by omega)
    exact ⟨p, q, hS p (by simp), hS q (by simp), hpq, le_rfl⟩

/-- Ledger L18: every solution has at least three distinct primes in `x y`. -/
theorem three_le_omega {x y : ℕ} (hs : IsSol x y) : 3 ≤ (x * y).primeFactors.card := by
  obtain ⟨hx, hy, hne, hA⟩ := hs
  by_contra hc
  push Not at hc
  obtain ⟨p, q, hp, hq, hpq, hS⟩ :=
    subset_pair (S := (x * y).primeFactors) (fun r hr => Nat.prime_of_mem_primeFactors hr)
      (by omega)
  have hxy : x * y ≠ 0 := by positivity
  have sx := (Nat.primeFactors_mono (dvd_mul_right x y) hxy).trans hS
  have sy := (Nat.primeFactors_mono (dvd_mul_left y x) hxy).trans hS
  rw [eq_two_prime_form hx.ne' hpq sx, eq_two_prime_form hy.ne' hpq sy] at hA
  obtain ⟨h1, h2⟩ := A_inj_two_primes hp hq hpq hA
  apply hne
  rw [eq_two_prime_form hx.ne' hpq sx, eq_two_prime_form hy.ne' hpq sy, h1, h2]

end GuyB11
