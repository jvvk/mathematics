import LeanProofs.GuyB11.ResultTwo

/-!
# Guy B11, ledger L28 (Codex round 10, Result 3)

Under `m ≥ b`, `c + 1 ∣ γ`, `M > Q` and `P ∣ E` the solution is a Mersenne pair.

Helpers: `pow_add_one_ne_two_pow` (`a^j + 1` is not a power of two for odd `a ≥ 3`, `j ≥ 2`),
`geom_two_pow` (a geometric sum `1 + z + ... + z^(n-1)` with odd `z ≥ 3` that is a power of two has
`n ≤ 2`), and `lte_geom` (lifting the exponent for `1 + z + ... + z^(n-1)`).
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- `E (z - 1) + 1 = z^n` identifies `E` with the geometric sum. -/
theorem eq_geom {z n E : ℕ} (hz : 2 ≤ z) (hE : E * (z - 1) + 1 = z ^ n) :
    E = ∑ i ∈ range n, z ^ i := by
  have h := geom_sum_mul_add (z - 1) n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ z)] at h
  have : E * (z - 1) = (∑ i ∈ range n, z ^ i) * (z - 1) := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) this

/-- The geometric sum of `n` odd terms has the parity of `n`. -/
theorem geom_mod_two {z n : ℕ} (hz : z % 2 = 1) : (∑ i ∈ range n, z ^ i) % 2 = n % 2 := by
  rw [Finset.sum_nat_mod]
  have : ∀ i ∈ range n, z ^ i % 2 = 1 := fun i _ => by rw [Nat.pow_mod, hz, one_pow]; rfl
  rw [Finset.sum_congr rfl this]
  simp

/-- An odd divisor of a power of two is `1`. -/
theorem odd_dvd_two_pow {o k : ℕ} (ho : o % 2 = 1) (h : o ∣ 2 ^ k) : o = 1 :=
  Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k (Nat.coprime_two_right.2 (Nat.odd_iff.2 ho))) h

/-- `a^j + 1` is not a power of two for odd `a ≥ 3` and `j ≥ 2`. -/
theorem pow_add_one_ne_two_pow {a j k : ℕ} (ha : 3 ≤ a) (hodd : a % 2 = 1) (hj : 2 ≤ j) :
    a ^ j + 1 ≠ 2 ^ k := by
  intro h
  rcases Nat.even_or_odd j with ⟨i, hi⟩ | hjo
  · -- even exponent: a^j + 1 ≡ 2 (mod 4)
    obtain ⟨e, he⟩ : ∃ e, a ^ i = 2 * e + 1 := ⟨a ^ i / 2, by
      have : a ^ i % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow]; rfl
      omega⟩
    have h4 : (a ^ j + 1) % 4 = 2 := by
      rw [hi, ← two_mul, pow_mul', he, show (2 * e + 1) ^ 2 = 4 * (e ^ 2 + e) + 1 by ring]
      omega
    have hk : 2 ≤ k := by
      by_contra hc; push Not at hc
      have : a ^ j + 1 ≤ 2 := by
        rw [h]; interval_cases k <;> norm_num
      have : a ≤ a ^ j := Nat.le_self_pow (by omega) a
      omega
    rw [h, show k = 2 + (k - 2) by omega, pow_add] at h4
    simp at h4
  · -- odd exponent: a^j + 1 = (a + 1) G with G odd
    have hz := geom_sum₂_mul (a : ℤ) (-1) j
    rw [Odd.neg_one_pow hjo, sub_neg_eq_add, sub_neg_eq_add] at hz
    have hG : ¬ (2 : ℤ) ∣ ∑ i ∈ range j, (a : ℤ) ^ i * (-1) ^ (j - 1 - i) := by
      apply not_dvd_geom_sum₂ Int.prime_two
      · rw [sub_neg_eq_add]; exact ⟨(a + 1) / 2, by omega⟩
      · intro h2; omega
      · intro h2
        have : (2 : ℤ) ∣ (j : ℤ) := h2
        have := Int.natCast_dvd_natCast.1 this
        obtain ⟨t, ht⟩ := hjo; omega
    generalize ∑ i ∈ range j, (a : ℤ) ^ i * (-1) ^ (j - 1 - i) = G at hz hG
    have hzk : G * ((a : ℤ) + 1) = 2 ^ k := by rw [hz]; exact_mod_cast h
    have hGodd : G.natAbs % 2 = 1 := by
      have : ¬ 2 ∣ G.natAbs := fun h2 => hG (Int.natAbs_dvd_natAbs.1 (by simpa using h2))
      omega
    have hGd : G.natAbs ∣ 2 ^ k := by
      have : G.natAbs * (a + 1) = 2 ^ k := by
        have := congrArg Int.natAbs hzk
        rw [Int.natAbs_mul, Int.natAbs_pow, show ((a : ℤ) + 1).natAbs = a + 1 by omega] at this
        simpa using this
      exact ⟨a + 1, this.symm⟩
    have hG1 := odd_dvd_two_pow hGodd hGd
    have hGpos : 0 < G := by
      by_contra hc; push Not at hc
      have : G * ((a : ℤ) + 1) ≤ 0 := by nlinarith only [hc]
      have : (0 : ℤ) < 2 ^ k := by positivity
      linarith
    have : G = 1 := by omega
    rw [this, one_mul] at hz
    have : a ^ j = a := by exact_mod_cast (by linarith : (a : ℤ) ^ j = a)
    have : a ^ 2 ≤ a ^ j := Nat.pow_le_pow_right (by omega) hj
    nlinarith

/-- A geometric sum `E = 1 + z + ... + z^(n-1)` (`z` odd, `z ≥ 3`) that is a power of two
has `n ≤ 2`. -/
theorem geom_two_pow : ∀ n z E k : ℕ, z % 2 = 1 → 3 ≤ z → 1 ≤ n →
    E * (z - 1) + 1 = z ^ n → E = 2 ^ k → n ≤ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z E k hz hz3 hn hE hk
  by_contra hc; push Not at hc
  have hEg := eq_geom (by omega) hE
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hno
  · -- n = 2 m with m ≥ 2
    have hm2 : 2 ≤ m := by omega
    have hz2 : 2 ≤ z ^ 2 := by nlinarith
    obtain ⟨G, hG⟩ : ∃ G, G * (z ^ 2 - 1) + 1 = (z ^ 2) ^ m :=
      ⟨∑ i ∈ range m, (z ^ 2) ^ i, by
        have h := geom_sum_mul_add (z ^ 2 - 1) m
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ z ^ 2)] at h⟩
    have hEG : E = (z + 1) * G := by
      have e1 : E * (z - 1) = (z + 1) * G * (z - 1) := by
        have h1 : (z ^ 2) ^ m = z ^ n := by rw [← pow_mul, hm]; ring_nf
        have h2 : z ^ 2 - 1 = (z + 1) * (z - 1) := by
          obtain ⟨y, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
          rw [Nat.add_sub_cancel]; ring_nf; omega
        rw [h2] at hG
        have : (z + 1) * G * (z - 1) = G * ((z + 1) * (z - 1)) := by ring
        omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) e1
    have hGd : G ∣ 2 ^ k := ⟨z + 1, by rw [← hk, hEG]; ring⟩
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hGd
    have hodd2 : z ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hz]
    have hz9 : 3 ≤ z ^ 2 := by nlinarith
    have := ih m (by omega) (z ^ 2) G j hodd2 hz9 (by omega) hG hj
    have hm2' : m = 2 := by omega
    subst hm2'
    -- G = 1 + z^2 is a power of two, but 1 + z^2 ≡ 2 (mod 4)
    have hG2 : G = z ^ 2 + 1 := by
      have : G * (z ^ 2 - 1) = (z ^ 2 + 1) * (z ^ 2 - 1) := by
        have h3 : (z ^ 2) ^ 2 = (z ^ 2 + 1) * (z ^ 2 - 1) + 1 := by
          obtain ⟨y, hy⟩ : ∃ y, z ^ 2 = y + 1 := ⟨z ^ 2 - 1, by omega⟩
          rw [hy, Nat.add_sub_cancel]; ring
        omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    obtain ⟨e, he⟩ : ∃ e, z = 2 * e + 1 := ⟨z / 2, by omega⟩
    have h4 : G % 4 = 2 := by
      rw [hG2, he, show (2 * e + 1) ^ 2 + 1 = 4 * (e ^ 2 + e) + 2 by ring]; omega
    have hj2 : 2 ≤ j := by
      by_contra hc'; push Not at hc'
      interval_cases j <;> simp_all
    rw [hj, show j = 2 + (j - 2) by omega, pow_add] at h4
    simp at h4
  · -- n odd ≥ 3: E is odd and greater than 1
    have hEodd : E % 2 = 1 := by
      rw [hEg, geom_mod_two hz]; exact Nat.odd_iff.1 hno
    have := odd_dvd_two_pow hEodd ⟨1, by rw [hk, mul_one]⟩
    have : z ≤ E * (z - 1) := by
      have : z ≤ z ^ n := Nat.le_self_pow (by omega) z
      have : z * z ≤ z ^ n := by
        calc z * z = z ^ 2 := by ring
          _ ≤ z ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have : z * 3 ≤ z * z := Nat.mul_le_mul_left z hz3
      omega
    rw [‹E = 1›, one_mul] at this
    omega

/-- Lifting the exponent for a geometric sum: if `p^α ∣ 1 + z + ... + z^(n-1)` and `p ∣ z - 1`
(with `4 ∣ z - 1` when `p = 2`) then `p^α ∣ n`. -/
theorem lte_geom {p z α n E : ℕ} (hp : p.Prime) (hz : 2 ≤ z)
    (hcase : (p ≠ 2 ∧ p ∣ z - 1) ∨ (p = 2 ∧ 4 ∣ z - 1)) (hn : 1 ≤ n)
    (hE : E * (z - 1) + 1 = z ^ n) (hd : p ^ α ∣ E) : p ^ α ∣ n := by
  have hE0 : E ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_add] at hE
    have : z ≤ z ^ n := Nat.le_self_pow (by omega) z
    omega
  have hs1 : z - 1 ≠ 0 := by omega
  have hmul : z ^ n - 1 = E * (z - 1) := by omega
  have hn0 : z ^ n - 1 ≠ 0 := by rw [hmul]; exact mul_ne_zero hE0 hs1
  have hfac : (z ^ n - 1).factorization p = E.factorization p + (z - 1).factorization p := by
    rw [hmul, Nat.factorization_mul hE0 hs1, Finsupp.add_apply]
  have hα : α ≤ E.factorization p := (hp.pow_dvd_iff_le_factorization hE0).1 hd
  rw [hp.pow_dvd_iff_le_factorization (by omega)]
  have hps : ¬ p ∣ z := by
    intro h
    have h1 : p ∣ z - 1 := by
      rcases hcase with ⟨_, h'⟩ | ⟨rfl, h'⟩
      · exact h'
      · exact (by norm_num : (2 : ℕ) ∣ 4).trans h'
    have := (Nat.dvd_sub h h1)
    rw [show z - (z - 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  rcases hcase with ⟨hp2, hdvd⟩ | ⟨rfl, hdvd⟩
  · have := Fact.mk hp
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have := Nat.multiplicity_pow_sub_pow hodd (x := z) (y := 1) (by omega)
      (by simpa using hdvd) hps (n := n) (by omega)
    rw [one_pow, Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp,
      Nat.multiplicity_eq_factorization hp] at this
    omega
  · rcases Nat.even_or_odd n with hev | hod
    · have hs2' : ¬ 2 ∣ z := fun h => by omega
      have := Nat.multiplicity_pow_two_sub_pow (x := z) (y := 1) (by omega)
        (by have : (2 : ℕ) ∣ 4 := by norm_num
            exact (by simpa using this.trans hdvd)) hs2' (n := n) (by omega) hev
      rw [one_pow, Nat.multiplicity_eq_factorization Nat.prime_two,
        Nat.multiplicity_eq_factorization Nat.prime_two, Nat.multiplicity_eq_factorization Nat.prime_two,
        Nat.multiplicity_eq_factorization Nat.prime_two] at this
      have h1 : (z + 1).factorization 2 = 1 := by
        obtain ⟨t, ht⟩ : ∃ t, z + 1 = 2 * t ∧ t % 2 = 1 := ⟨(z + 1) / 2, by omega, by omega⟩
        rw [ht.1, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (by omega)]
      omega
    · have hodd : z % 2 = 1 := by omega
      have hEodd : E % 2 = 1 := by
        rw [eq_geom hz hE, geom_mod_two hodd]; exact Nat.odd_iff.1 hod
      have : E.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      omega

/-- The `r` step of Result 3: `U ≥ Q + r` and `U^2 W Q < (W Q + r)(Q + 1)^2` force `r = 1`,
`U = Q + 1` (with `W ≥ 2` when `r = 2`). -/
theorem r_step {Q W U r : ℕ} (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hr : 1 ≤ r) (hUr : Q + r ≤ U)
    (hU : U * U * (W * Q) < (W * Q + r) * (Q + 1) ^ 2) (h2 : r = 2 → 2 ≤ W) :
    r = 1 ∧ U = Q + 1 := by
  have hUU : (Q + r) * (Q + r) * (W * Q) ≤ U * U * (W * Q) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hUr hUr)
  have hWQ : 0 < W * Q := by positivity
  rcases (show r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with h1 | h1 | h1
  · refine ⟨h1, ?_⟩
    subst h1
    by_contra hne
    have hU2 : Q + 2 ≤ U := by omega
    have a1 : (Q + 2) * (Q + 2) * (W * Q) ≤ U * U * (W * Q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hU2 hU2)
    have a2 : (W * Q + 1) * (Q + 1) ^ 2 ≤ W * (Q + 1) * (Q + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by nlinarith only [hW])
    have : (Q + 2) * (Q + 2) * Q * W < (Q + 1) ^ 3 * W := by nlinarith only [a1, a2, hU]
    have := Nat.lt_of_mul_lt_mul_right this
    nlinarith only [this, hQ]
  · exfalso
    subst h1
    have hW2 := h2 rfl
    have a2 : (W * Q + 2) * (Q + 1) ^ 2 ≤ W * (Q + 1) * (Q + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by nlinarith only [hW2])
    have : (Q + 2) * (Q + 2) * Q * W < (Q + 1) ^ 3 * W := by nlinarith only [hUU, a2, hU]
    have := Nat.lt_of_mul_lt_mul_right this
    nlinarith only [this, hQ]
  · exfalso
    have a2 : (W * Q + r) * (Q + 1) ^ 2 ≤ W * (Q + r) * (Q + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by nlinarith only [hW])
    have : (Q + r) * ((Q + r) * Q) * W < (Q + r) * ((Q + 1) ^ 2 * W) := by
      nlinarith only [hUU, a2, hU]
    rw [show (Q + r) * ((Q + r) * Q) * W = (Q + r) * Q * W * (Q + r) by ring,
      show (Q + r) * ((Q + 1) ^ 2 * W) = (Q + 1) ^ 2 * W * (Q + r) by ring] at this
    have b2 := Nat.lt_of_mul_lt_mul_right this
    have b3 : (Q + r) * Q < (Q + 1) ^ 2 := Nat.lt_of_mul_lt_mul_right b2
    nlinarith only [b3, hQ, h1]

/-- Ledger L28 (Codex round 10, Result 3): if `m ≥ b`, `c + 1 ∣ γ`, `q^b < s^(c+1)` and
`p^α ∣ E = (s^(c+1) s^γ - 1)/(s^(c+1) - 1)`, the solution is the Mersenne pair
`p = 2`, `m = b = 1`, `c = 0`, `γ = 1`, `q = 2^u - 1`, `s = 2^(u+α) - 1`. -/
theorem L28 {p q s u m α b γ c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hu : 1 ≤ u) (hm : 1 ≤ m) (hα : 1 ≤ α)
    (hb : 1 ≤ b) (hγ : 1 ≤ γ) (hbm : b ≤ m) (hcγ : c + 1 ∣ γ) (hMQ : q ^ b < s ^ (c + 1))
    (hPE : p ^ α * (s ^ (c + 1) - 1) ∣ s ^ (c + 1) * s ^ γ - 1)
    (h : A (p ^ (u - 1 + α) * q ^ (m - 1 + b) * s ^ c) = A (p ^ (u - 1) * q ^ (m - 1) * s ^ (c + γ))) :
    p = 2 ∧ m = 1 ∧ b = 1 ∧ c = 0 ∧ γ = 1 ∧ q = 2 ^ u - 1 ∧ s = 2 ^ (u + α) - 1 := by
  obtain ⟨W, D, f, V, Y, g, H, Z, h', ⟨hW, hD, hf, hWd, eD, ef, cFD, cpD⟩,
    ⟨hV, hY, hg, hVd, eY, eg, cBY, cqY⟩, ⟨hH, hZ, hh, hHd, eZ, eh, cEZ, csZ⟩, heq⟩ :=
    setup10 hp hq hs hpq hps hqs hu hm hα hb hγ h
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hs2 := hs.two_le
  have hP2 : 2 ≤ p ^ α := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hQ2 : 2 ≤ q ^ b := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hS2 : 2 ≤ s ^ γ := le_trans hs2 (Nat.le_self_pow (by omega) s)
  have hQX : q ^ b ≤ q ^ m := Nat.pow_le_pow_right hq.pos hbm
  have hXQ2 : b < m → 2 * q ^ b ≤ q ^ m := fun hlt => by
    calc 2 * q ^ b ≤ q * q ^ b := Nat.mul_le_mul_right _ hq2
      _ = q ^ (b + 1) := by ring
      _ ≤ q ^ m := Nat.pow_le_pow_right hq.pos hlt
  have cQS : (q ^ b).Coprime (s ^ γ) := ((Nat.coprime_primes hq hs).2 hqs).pow _ _
  have cQY : (q ^ b).Coprime Y := Nat.Coprime.pow_left b cqY
  -- Z = 1 and S = M^t
  rw [Nat.gcd_eq_left hcγ] at hHd
  subst hHd
  have hZ1 : Z = 1 := by
    have : (s ^ (c + 1) - 1) * Z = (s ^ (c + 1) - 1) * 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  subst hZ1
  obtain ⟨t, ht⟩ := hcγ
  have hSt : s ^ γ = (s ^ (c + 1)) ^ t := by rw [ht, pow_mul]
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht; omega
    · exact h0
  simp only [mul_one] at heq cEZ hPE ⊢
  -- (M - 1) E + 1 = M S, P ∣ E
  have hHE : (s ^ (c + 1) - 1) * (s ^ γ + h') + 1 = s ^ (c + 1) * s ^ γ := by
    obtain ⟨M', hM'⟩ : ∃ M', s ^ (c + 1) = M' + 1 := ⟨s ^ (c + 1) - 1, by omega⟩
    rw [hM', Nat.add_sub_cancel] at eh ⊢
    rw [mul_add, show (M' + 1) * s ^ γ = M' * s ^ γ + s ^ γ by ring]; omega
  obtain ⟨U, hU⟩ : p ^ α ∣ s ^ γ + h' := by
    have : p ^ α * (s ^ (c + 1) - 1) ∣ (s ^ γ + h') * (s ^ (c + 1) - 1) := by
      rw [show (s ^ γ + h') * (s ^ (c + 1) - 1) = s ^ (c + 1) * s ^ γ - 1 by
        rw [mul_comm]; omega]
      exact hPE
    exact Nat.dvd_of_mul_dvd_mul_right (by omega) this
  have hEM : (s ^ γ + h') * (s ^ (c + 1) - 1) + 1 = (s ^ (c + 1)) ^ (t + 1) := by
    rw [pow_succ (s ^ (c + 1)) t, ← hSt, mul_comm (s ^ γ + h'), hHE, mul_comm]
  have hqodd : p = 2 → q % 2 = 1 := fun hp2' => by
    rcases Nat.Prime.eq_two_or_odd hq with h1 | h1
    · exact absurd (hp2'.trans h1.symm) hpq
    · exact h1
  have hsodd' : p = 2 → s % 2 = 1 := fun hp2' => by
    rcases Nat.Prime.eq_two_or_odd hs with h1 | h1
    · exact absurd (hp2'.trans h1.symm) hps
    · exact h1
  -- record the gcd exponent
  have hg1 : 1 ≤ Nat.gcd u α := Nat.pos_of_ne_zero (by simp [Nat.gcd_eq_zero_iff]; omega)
  have hwP : p ^ Nat.gcd u α ∣ p ^ α := Nat.pow_dvd_pow p (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right u α))
  generalize hPg : p ^ α = P at *
  generalize hQg : q ^ b = Q at *
  generalize hSg : s ^ γ = S at *
  generalize hLg : p ^ u = L at *
  generalize hXg : q ^ m = X at *
  generalize hMg : s ^ (c + 1) = M at *
  generalize hw : p ^ Nat.gcd u α = w at *
  have hM2 : 3 ≤ M := by omega
  -- Q F B = S D Y U and the identity (I)
  have hQFB : Q * (P * D + f) * (Q * Y + g) = S * D * Y * U := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P)
    rw [show P * (Q * (P * D + f) * (Q * Y + g)) = P * Q * (P * D + f) * (Q * Y + g) by ring, heq, hU]
    ring
  have hI : Q * Q * (P * D + f) * (Q * Y + g) * (S + h') = U * U * (P * D) * (Q * Y) * S := by
    rw [hU, show Q * Q * (P * D + f) * (Q * Y + g) * (P * U) = Q * P * U * (Q * (P * D + f) *
      (Q * Y + g)) by ring, hQFB]; ring
  -- bounds
  have hgY : g ≤ Y := by
    have : V * g ≤ V * Y := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hhQ : h' * Q < S := by
    have : h' * Q ≤ h' * (M - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_comm h' (M - 1)] at this; omega
  have hUQ : Q < U := by
    have a1 : P * D < P * D + f := by omega
    have a2 : Q * Y < Q * Y + g := by omega
    have a3 : S < S + h' := by omega
    have : Q * Q * (P * D) * (Q * Y) * S < Q * Q * (P * D + f) * (Q * Y + g) * (S + h') := by
      have b1 : Q * Q * (P * D) * (Q * Y) < Q * Q * (P * D + f) * (Q * Y + g) := by
        apply Nat.mul_lt_mul_of_lt_of_le
        · exact Nat.mul_lt_mul_of_pos_left a1 (by positivity)
        · omega
        · positivity
      exact Nat.mul_lt_mul_of_lt_of_le b1 a3.le (by omega)
    rw [hI] at this
    have : Q * Q * ((P * D) * (Q * Y) * S) < U * U * ((P * D) * (Q * Y) * S) := by
      rw [show Q * Q * ((P * D) * (Q * Y) * S) = Q * Q * (P * D) * (Q * Y) * S by ring,
        show U * U * ((P * D) * (Q * Y) * S) = U * U * (P * D) * (Q * Y) * S by ring]; exact this
    have := Nat.lt_of_mul_lt_mul_right this
    nlinarith only [this]
  -- r = Q / gcd(Q, D)
  obtain ⟨r, hr⟩ : Nat.gcd Q D ∣ Q := Nat.gcd_dvd_left Q D
  obtain ⟨D', hD'⟩ : Nat.gcd Q D ∣ D := Nat.gcd_dvd_right Q D
  have hG0 : 0 < Nat.gcd Q D := Nat.gcd_pos_of_pos_left _ (by omega)
  have cr : r.Coprime D' := by
    have := Nat.coprime_div_gcd_div_gcd (m := Q) (n := D) hG0
    rwa [Nat.div_eq_of_eq_mul_left hG0 (by rw [mul_comm]; exact hr),
      Nat.div_eq_of_eq_mul_left hG0 (by rw [mul_comm]; exact hD')] at this
  generalize Nat.gcd Q D = G at hr hD' hG0 cr
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, mul_zero] at hr; omega
    · exact h0
  have hD'1 : 1 ≤ D' := by
    rcases Nat.eq_zero_or_pos D' with h0 | h0
    · rw [h0, mul_zero] at hD'; omega
    · exact h0
  have hrU : r ∣ U := by
    have hQDU : Q ∣ D * U := by
      have e : S * Y * (D * U) = Q * ((P * D + f) * (Q * Y + g)) := by
        rw [show S * Y * (D * U) = S * D * Y * U by ring, ← hQFB]; ring
      have : Q ∣ S * Y * (D * U) := ⟨_, e⟩
      exact (Nat.Coprime.mul_right cQS cQY).dvd_of_dvd_mul_left this
    rw [hr, hD', mul_assoc] at hQDU
    exact cr.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hG0 hQDU)
  have hUr : Q + r ≤ U := by
    obtain ⟨u1, hu1⟩ := hrU
    have : G < u1 := by
      rw [hr, hu1, mul_comm] at hUQ; exact Nat.lt_of_mul_lt_mul_left hUQ
    rw [hr, hu1]; nlinarith only [this, hr1]
  have hQrD : Q ≤ r * D := by
    rw [hr, hD', mul_comm r]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hD'1)
  -- the combined bound U^2 W Q < (W Q + r)(Q+1)^2
  have hUb : U * U * (W * Q) < (W * Q + r) * (Q + 1) ^ 2 := by
    have iF : (P * D + f) * (W * Q) < P * D * (W * Q + r) := by
      have : f * W * Q < P * Q := Nat.mul_lt_mul_of_pos_right (by rw [mul_comm]; omega) (by omega)
      have : P * Q ≤ P * (r * D) := Nat.mul_le_mul_left _ hQrD
      nlinarith only [this, ‹f * W * Q < P * Q›]
    have iB : (Q * Y + g) * Q ≤ Q * Y * (Q + 1) := by nlinarith only [hgY]
    have iE : (S + h') * Q < S * (Q + 1) := by nlinarith only [hhQ]
    have c1 : (P * D + f) * (W * Q) * ((Q * Y + g) * Q) ≤ P * D * (W * Q + r) * (Q * Y * (Q + 1)) :=
      Nat.mul_le_mul iF.le iB
    have c2 : (P * D + f) * (W * Q) * ((Q * Y + g) * Q) * ((S + h') * Q) <
        P * D * (W * Q + r) * (Q * Y * (Q + 1)) * (S * (Q + 1)) :=
      Nat.mul_lt_mul_of_le_of_lt c1 iE (by positivity)
    have c3 : (P * D * (Q * Y) * S * (Q * Q)) * (U * U * (W * Q)) <
        (P * D * (Q * Y) * S * (Q * Q)) * ((W * Q + r) * (Q + 1) ^ 2) := by
      have e1 : (P * D * (Q * Y) * S * (Q * Q)) * (U * U * (W * Q)) =
          (U * U * (P * D) * (Q * Y) * S) * (W * Q * Q * Q) := by ring
      have e2 : (P * D + f) * (W * Q) * ((Q * Y + g) * Q) * ((S + h') * Q) * (Q * Q) =
          (Q * Q * (P * D + f) * (Q * Y + g) * (S + h')) * (W * Q * Q * Q) := by ring
      rw [e1, ← hI, ← e2]
      have := Nat.mul_lt_mul_of_pos_right c2 (by positivity : 0 < Q * Q)
      calc _ < P * D * (W * Q + r) * (Q * Y * (Q + 1)) * (S * (Q + 1)) * (Q * Q) := this
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left c3
  have hr2 : r = 2 → 2 ≤ W := by
    intro hr2
    have hrQ : r ∣ q ^ b := by rw [hQg, hr]; exact dvd_mul_left r G
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).1 hrQ
    have hq2' : q = 2 := by
      rw [hr2] at hi
      rcases i with _ | i
      · simp at hi
      · have : q ∣ 2 := ⟨q ^ i, by rw [hi]; ring⟩
        exact ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
    have : 3 ≤ p := by
      rcases Nat.Prime.eq_two_or_odd hp with h1 | h1
      · exact absurd (h1.trans hq2'.symm) hpq
      · omega
    have : 3 ≤ w := by rw [← hw]; exact le_trans this (Nat.le_self_pow (by omega) p)
    omega
  obtain ⟨hr1', hUq⟩ := r_step (by omega) hW hr1 hUr hUb hr2
  subst hr1'
  subst hUq
  -- D = Q C
  simp only [mul_one] at hr
  subst hr
  have hDC : D = Q * D' := hD'
  clear hD'
  generalize D' = C at *
  have hFB : (Q * Y + g) * (P * D + f) = S * (Q + 1) * C * Y := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q)
    rw [show Q * ((Q * Y + g) * (P * D + f)) = Q * (P * D + f) * (Q * Y + g) by ring, hQFB, hDC]
    ring
  rcases lt_or_eq_of_le hbm with hlt | heqbm
  · -- X > Q
    exfalso
    have hX2 := hXQ2 hlt
    have hgY' : g < Y := by
      have : V * g < V * Y := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    by_cases hWC : 2 ≤ W * C
    · have iF : (P * D + f) * (2 * Q) < P * D * (2 * Q + 1) := by
        have : 2 * f < P * C := by
          have h1 : 2 * f ≤ W * C * f := Nat.mul_le_mul_right _ hWC
          have h2 : W * f * C < P * C := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          nlinarith only [h1, h2]
        have := Nat.mul_lt_mul_of_pos_left this (by omega : 0 < Q)
        rw [hDC]; nlinarith only [this]
      have iB : (Q * Y + g) * (2 * Q + 1) < Q * Y * (2 * Q + 2) := by
        have : V * (g * (2 * Q + 1)) < V * (Q * Y) := by
          have e1 : V * g = Q - 1 := by omega
          have e2 : V * Y = X - 1 := by omega
          rw [show V * (g * (2 * Q + 1)) = (V * g) * (2 * Q + 1) by ring,
            show V * (Q * Y) = Q * (V * Y) by ring, e1, e2]
          obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          have : 2 * Q' + 1 ≤ X - 1 := by omega
          nlinarith only [this]
        have := Nat.lt_of_mul_lt_mul_left this
        nlinarith only [this]
      have iE : (S + h') * Q < S * (Q + 1) := by nlinarith only [hhQ]
      have c1 : (P * D + f) * (2 * Q) * ((Q * Y + g) * (2 * Q + 1)) <
          P * D * (2 * Q + 1) * (Q * Y * (2 * Q + 2)) :=
        Nat.mul_lt_mul'' iF iB
      have c2 : (P * D + f) * (2 * Q) * ((Q * Y + g) * (2 * Q + 1)) * ((S + h') * Q) <
          P * D * (2 * Q + 1) * (Q * Y * (2 * Q + 2)) * (S * (Q + 1)) :=
        Nat.mul_lt_mul'' c1 iE
      have := Nat.mul_lt_mul_of_pos_right c2 (by positivity : 0 < Q * Q)
      have e1 : (P * D + f) * (2 * Q) * ((Q * Y + g) * (2 * Q + 1)) * ((S + h') * Q) * (Q * Q) =
          (Q * Q * (P * D + f) * (Q * Y + g) * (S + h')) * (2 * Q * (2 * Q + 1) * Q) := by ring
      rw [e1, hI] at this
      have : (Q + 1) * (Q + 1) * (P * D) * (Q * Y) * S * (2 * Q * (2 * Q + 1) * Q) <
          (Q + 1) * (Q + 1) * (P * D) * (Q * Y) * S * (2 * Q * (2 * Q + 1) * Q) := by
        calc _ < _ := this
          _ = _ := by ring
      exact lt_irrefl _ this
    · have hW1 : W = 1 := by
        have : W * 1 ≤ W * C := Nat.mul_le_mul_left _ (by omega)
        omega
      have hC1 : C = 1 := by rw [hW1, one_mul] at hWC; omega
      subst hW1; subst hC1
      have hp2' : p = 2 := by
        have : w = 2 := by omega
        have : p ≤ w := by rw [← hw]; exact Nat.le_self_pow (by omega) p
        omega
      have hD : D = Q := by rw [hDC, mul_one]
      clear hDC
      subst D
      have hL : L = Q + 1 := by omega
      have hE2 : S + h' = 2 ^ (α + u) := by
        rw [hU, pow_add, ← hp2', hPg, hLg, hL]
      have hModd : M % 2 = 1 := by rw [← hMg, Nat.pow_mod, hsodd' hp2']; simp
      have := geom_two_pow (t + 1) M (S + h') (α + u) hModd hM2 (by omega) hEM hE2
      have ht1' : t = 1 := by omega
      subst ht1'
      have hSM : S = M := by rw [hSt, pow_one]
      have hh1 : h' = 1 := by
        rw [hSM] at eh
        have : (M - 1) * h' = (M - 1) * 1 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hFS : P * Q + f = S := by
        rw [hh1] at hU; have : P * (Q + 1) = P * Q + P := by ring
        omega
      rw [hFS] at hFB
      have : Q * Y + g = (Q + 1) * Y := by
        have : (Q * Y + g) * S = (Q + 1) * Y * S := by rw [hFB]; ring
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      nlinarith only [this, hgY']
  · -- X = Q
    subst b
    rw [Nat.gcd_self] at hVd
    have hXQ : X = Q := hXg.symm.trans hQg
    subst X
    have hY1 : Y = 1 := by
      have : V * Y = V * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hg1' : g = 1 := by
      have : V * g = V * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    subst hY1; subst hg1'
    have hFSC : P * D + f = S * C := by
      have : (Q * 1 + 1) * (P * D + f) = (Q * 1 + 1) * (S * C) := by rw [hFB]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hC1 : C = 1 := by
      have h1 : C ∣ P * D + f := ⟨S, by rw [hFSC, mul_comm]⟩
      have h2 : C ∣ D := ⟨Q, by rw [hDC, mul_comm]⟩
      exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 cFD |>.symm |>.coprime_dvd_left h2 |>.symm) dvd_rfl
    subst hC1
    have hD : D = Q := by rw [hDC, mul_one]
    clear hDC
    subst D
    rw [mul_one] at hFSC
    -- E = P (Q + 1), E - 1 = M h'
    have hEP : S + h' = P * (Q + 1) := hU
    have hMh : M * h' + 1 = P * (Q + 1) := by
      obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [hM', Nat.add_sub_cancel] at eh
      rw [hM']; nlinarith only [eh, hEP]
    have hhf : h' + f = P := by
      have : P * (Q + 1) = P * Q + P := by ring
      omega
    by_cases hW1 : W = 1
    · subst hW1
      have hp2' : p = 2 := by
        have : w = 2 := by omega
        have : p ≤ w := by rw [← hw]; exact Nat.le_self_pow (by omega) p
        omega
      have hh1 : h' = 1 := by omega
      have hSM : S = M := by rw [hh1] at eh; omega
      have hγc : γ = c + 1 := by
        rw [← hSg, ← hMg] at hSM
        exact Nat.pow_right_injective hs.two_le hSM
      have hL : L = Q + 1 := by omega
      have hQ2u : q ^ m + 1 = 2 ^ u := by rw [hQg, ← hL, ← hLg, hp2']
      have hS2u : s ^ γ + 1 = 2 ^ (u + α) := by
        rw [hSg, pow_add, ← hp2', hLg, hPg, hL]; linarith
      have hb1 : m = 1 := by
        by_contra hc
        exact pow_add_one_ne_two_pow (by have := hq.two_le; have := hqodd hp2'; omega)
          (hqodd hp2') (by omega) hQ2u
      have hγ1 : γ = 1 := by
        by_contra hc
        exact pow_add_one_ne_two_pow (by have := hs.two_le; have := hsodd' hp2'; omega)
          (hsodd' hp2') (by omega) hS2u
      subst hb1; subst hγ1
      refine ⟨hp2', rfl, rfl, by omega, rfl, ?_, ?_⟩
      · rw [pow_one] at hQ2u; omega
      · rw [pow_one] at hS2u; omega
    · exfalso
      have hW2 : 2 ≤ W := by omega
      have hwW : w = W + 1 := by omega
      have hwf : w ∣ f - 1 := by
        have : w ∣ P + (f - 1) := ⟨f, by rw [hwW, add_mul, one_mul]; omega⟩
        exact (Nat.dvd_add_right hwP).1 this
      have hwM : w ∣ M - 1 := by
        have h1 : ((M - 1 : ℕ) : ℤ) = ((P * (Q + 1) : ℕ) : ℤ) - 1 - ((M * h' : ℕ) : ℤ) +
            (P : ℤ) * ((M : ℤ) - (Q + 1)) - (M : ℤ) * ((f - 1 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 1 ≤ f)]
          have : (h' : ℤ) = P - f := by omega
          rw [this]; ring
        have h2 : ((P * (Q + 1) : ℕ) : ℤ) - 1 - ((M * h' : ℕ) : ℤ) = 0 := by omega
        rw [h2, zero_add] at h1
        have : (w : ℤ) ∣ ((M - 1 : ℕ) : ℤ) := by
          rw [h1]
          exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hwP) _)
            (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hwf) _)
        exact Int.natCast_dvd_natCast.1 this
      have hh2 : 2 ≤ h' := by
        have : 2 * f ≤ W * f := Nat.mul_le_mul_right _ hW2
        omega
      have ht2 : 2 ≤ t := by
        by_contra hc
        have : t = 1 := by omega
        subst this
        rw [pow_one] at hSt
        have : (M - 1) * h' = (M - 1) * 1 := by rw [hSt] at eh; omega
        have := Nat.eq_of_mul_eq_mul_left (by omega) this
        omega
      have hMQ1 : Q + 1 < M := by
        have a1 : M * h' ≤ M * (P - 1) := Nat.mul_le_mul_left _ (by omega)
        have a2 : (Q + 1) * (P - 1) < M * (P - 1) := by
          obtain ⟨P', hP'⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
          rw [hP', Nat.add_sub_cancel] at a1 ⊢
          rw [hP'] at hMh
          linarith only [a1, hMh, (by omega : 1 ≤ Q)]
        exact Nat.lt_of_mul_lt_mul_right a2
      have hcase : (p ≠ 2 ∧ p ∣ M - 1) ∨ (p = 2 ∧ 4 ∣ M - 1) := by
        have hpw : p ∣ w := by rw [← hw]; exact dvd_pow_self p (by omega)
        by_cases hp2' : p = 2
        · right
          refine ⟨hp2', ?_⟩
          have h4 : 4 ∣ w := by
            rw [← hw, hp2']
            have : 2 ≤ Nat.gcd u α := by
              by_contra hc
              have : Nat.gcd u α = 1 := by omega
              rw [← hw, hp2', this] at hwW; omega
            simpa using Nat.pow_dvd_pow 2 this
          exact h4.trans hwM
        · exact Or.inl ⟨hp2', hpw.trans hwM⟩
      have hPt := lte_geom hp (by omega) hcase (by omega) hEM (by rw [hPg]; exact ⟨Q + 1, hU⟩)
      rw [hPg] at hPt
      have hPle : P ≤ t + 1 := Nat.le_of_dvd (by omega) hPt
      have hpow : t - 2 + 3 ≤ M ^ (t - 2 + 1) := pow_ge_add_three hM2 (t - 2)
      rw [show t - 2 + 3 = t + 1 by omega, show t - 2 + 1 = t - 1 by omega] at hpow
      have hSM : M * (t + 1) ≤ S := by
        rw [hSt, show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
        rw [show t - 1 + 1 + 1 = t + 1 by omega]
        exact Nat.mul_le_mul_right _ hpow
      have : M * P ≤ S := le_trans (Nat.mul_le_mul_left _ hPle) hSM
      have : (Q + 1) * P < M * P := Nat.mul_lt_mul_of_pos_right hMQ1 (by omega)
      nlinarith only [this, ‹M * P ≤ S›, hEP, hh2]

end GuyB11
