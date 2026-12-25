import LeanProofs.GuyB11.TheoremI

/-!
# Guy B11, Codex round 10: the shared setup

For `x = p^(u-1+α) q^(m-1+b) s^c`, `y = p^(u-1) q^(m-1) s^(c+γ)` (distinct primes, `u, m ≥ 1`),
`A x = A y` becomes, with `L = p^u, X = q^m, M = s^(c+1), P = p^α, Q = q^b, S = s^γ`,
`P Q (L P - 1)(X Q - 1)(M - 1) = S (L - 1)(X - 1)(M S - 1)` (`core_eq`). Dividing each
`p^i - 1` by `W = p^gcd(u,α) - 1` (`ppdata`) gives the reduced equation
`P Q F B Z = S D Y E` with `F = P D + f`, `B = Q Y + g`, `E = S Z + h` (`setup10`).
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- Prime-power data: `W = p^gcd(u,α) - 1`, `W D + 1 = p^u`, `W f + 1 = p^α`,
`gcd(P D + f, D) = 1` and `gcd(p, D) = 1`. -/
theorem ppdata {p u α : ℕ} (hp : 1 < p) (hu : 1 ≤ u) (hα : 1 ≤ α) :
    ∃ W D f : ℕ, 1 ≤ W ∧ 1 ≤ D ∧ 1 ≤ f ∧ W = p ^ Nat.gcd u α - 1 ∧ W * D + 1 = p ^ u ∧
      W * f + 1 = p ^ α ∧ (p ^ α * D + f).Coprime D ∧ p.Coprime D := by
  have hg : 1 ≤ Nat.gcd u α := Nat.pos_of_ne_zero (by simp [Nat.gcd_eq_zero_iff]; omega)
  have hpg : p ≤ p ^ Nat.gcd u α := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hg
  have hpu : p ≤ p ^ u := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hu
  have hpa : p ≤ p ^ α := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hα
  obtain ⟨D, hD⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff hp).2 (Nat.gcd_dvd_left u α)
  obtain ⟨f, hf⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff hp).2 (Nat.gcd_dvd_right u α)
  have hW : 1 ≤ p ^ Nat.gcd u α - 1 := by omega
  have eD : (p ^ Nat.gcd u α - 1) * D + 1 = p ^ u := by omega
  have ef : (p ^ Nat.gcd u α - 1) * f + 1 = p ^ α := by omega
  have hD1 : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, mul_zero] at eD; omega
    · exact h0
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, mul_zero] at ef; omega
    · exact h0
  refine ⟨_, D, f, hW, hD1, hf1, rfl, eD, ef, ?_, ?_⟩
  · have h := Nat.pow_sub_one_gcd_pow_sub_one p (u + α) u
    rw [show Nat.gcd (u + α) u = Nat.gcd u α by
      rw [add_comm, Nat.gcd_add_self_left, Nat.gcd_comm]] at h
    have hF : p ^ (u + α) - 1 = (p ^ Nat.gcd u α - 1) * (p ^ α * D + f) := by
      have : p ^ (u + α) = p ^ α * p ^ u := by rw [pow_add, mul_comm]
      have h1 : 1 ≤ p ^ (u + α) := Nat.one_le_pow _ _ (by omega)
      rw [mul_add, show (p ^ Nat.gcd u α - 1) * (p ^ α * D) = p ^ α * ((p ^ Nat.gcd u α - 1) * D)
        by ring]
      have : p ^ α * ((p ^ Nat.gcd u α - 1) * D) + p ^ α = p ^ α * p ^ u := by
        rw [← eD]; ring
      omega
    rw [hF, hD, Nat.gcd_mul_left] at h
    have : (p ^ Nat.gcd u α - 1) * Nat.gcd (p ^ α * D + f) D = (p ^ Nat.gcd u α - 1) * 1 := by
      rw [h, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · exact (coprime_self_pow_sub_one (n := u) hp hu).coprime_dvd_right
      ⟨p ^ Nat.gcd u α - 1, by rw [hD, mul_comm]⟩

/-- `A x = A y` without `σ`, in integers. -/
theorem core_eq {p q s u m α b γ c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hu : 1 ≤ u) (hm : 1 ≤ m)
    (h : A (p ^ (u - 1 + α) * q ^ (m - 1 + b) * s ^ c) = A (p ^ (u - 1) * q ^ (m - 1) * s ^ (c + γ))) :
    (p : ℤ) ^ α * (q : ℤ) ^ b * ((p : ℤ) ^ u * (p : ℤ) ^ α - 1) * ((q : ℤ) ^ m * (q : ℤ) ^ b - 1) *
        ((s : ℤ) ^ (c + 1) - 1) =
      (s : ℤ) ^ γ * ((p : ℤ) ^ u - 1) * ((q : ℤ) ^ m - 1) *
        ((s : ℤ) ^ (c + 1) * (s : ℤ) ^ γ - 1) := by
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have cpq : ∀ i j, (p ^ i).Coprime (q ^ j) := fun i j => ((Nat.coprime_primes hp hq).2 hpq).pow _ _
  have cps : ∀ i j, (p ^ i).Coprime (s ^ j) := fun i j => ((Nat.coprime_primes hp hs).2 hps).pow _ _
  have cqs : ∀ i j, (q ^ i).Coprime (s ^ j) := fun i j => ((Nat.coprime_primes hq hs).2 hqs).pow _ _
  have split : ∀ i j k, A (p ^ i * q ^ j * s ^ k) = A (p ^ i) * A (q ^ j) * A (s ^ k) := by
    intro i j k
    rw [A_mul_of_coprime (Nat.coprime_mul_iff_left.2 ⟨cps i k, cqs j k⟩), A_mul_of_coprime (cpq i j)]
  rw [split, split] at h
  simp only [A] at h
  have e : ∀ {r : ℕ}, r.Prime → ∀ e, (σ 1 (r ^ e) : ℤ) * ((r : ℤ) - 1) = (r : ℤ) ^ (e + 1) - 1 := by
    intro r hr e
    have := sigma_pow_mul r e hr
    have h1 : 1 ≤ r := hr.one_lt.le
    have : ((σ 1 (r ^ e) * (r - 1) + 1 : ℕ) : ℤ) = ((r ^ (e + 1) : ℕ) : ℤ) := by rw [this]
    push_cast [Nat.cast_sub h1] at this
    linarith
  have hz := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at hz
  have T0 : (p : ℤ) ^ u' * (q : ℤ) ^ m' * (s : ℤ) ^ c ≠ 0 := by
    have := hp.pos; have := hq.pos; have := hs.pos
    positivity
  have hc : (p : ℤ) ^ α * (q : ℤ) ^ b * (σ 1 (p ^ (u' + α)) : ℤ) * (σ 1 (q ^ (m' + b)) : ℤ) *
      (σ 1 (s ^ c) : ℤ) = (s : ℤ) ^ γ * (σ 1 (p ^ u') : ℤ) * (σ 1 (q ^ m') : ℤ) *
      (σ 1 (s ^ (c + γ)) : ℤ) := by
    apply mul_left_cancel₀ T0
    rw [pow_add (p : ℤ), pow_add (q : ℤ), pow_add (s : ℤ)] at hz
    linear_combination hz
  have e1 := e hp (u' + α)
  have e2 := e hq (m' + b)
  have e3 := e hs c
  have e4 := e hp u'
  have e5 := e hq m'
  have e6 := e hs (c + γ)
  rw [show u' + α + 1 = (u' + 1) + α by ring, pow_add (p : ℤ)] at e1
  rw [show m' + b + 1 = (m' + 1) + b by ring, pow_add (q : ℤ)] at e2
  rw [show c + γ + 1 = (c + 1) + γ by ring, pow_add (s : ℤ)] at e6
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
  linear_combination ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((s : ℤ) - 1) * hc

/-- The shared setup of round 10: the reduced data at each prime and `P Q F B Z = S D Y E`. -/
theorem setup10 {p q s u m α b γ c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hu : 1 ≤ u) (hm : 1 ≤ m) (hα : 1 ≤ α)
    (hb : 1 ≤ b) (hγ : 1 ≤ γ)
    (h : A (p ^ (u - 1 + α) * q ^ (m - 1 + b) * s ^ c) = A (p ^ (u - 1) * q ^ (m - 1) * s ^ (c + γ))) :
    ∃ W D f V Y g H Z h' : ℕ,
      (1 ≤ W ∧ 1 ≤ D ∧ 1 ≤ f ∧ W = p ^ Nat.gcd u α - 1 ∧ W * D + 1 = p ^ u ∧
        W * f + 1 = p ^ α ∧ (p ^ α * D + f).Coprime D ∧ p.Coprime D) ∧
      (1 ≤ V ∧ 1 ≤ Y ∧ 1 ≤ g ∧ V = q ^ Nat.gcd m b - 1 ∧ V * Y + 1 = q ^ m ∧
        V * g + 1 = q ^ b ∧ (q ^ b * Y + g).Coprime Y ∧ q.Coprime Y) ∧
      (1 ≤ H ∧ 1 ≤ Z ∧ 1 ≤ h' ∧ H = s ^ Nat.gcd (c + 1) γ - 1 ∧ H * Z + 1 = s ^ (c + 1) ∧
        H * h' + 1 = s ^ γ ∧ (s ^ γ * Z + h').Coprime Z ∧ s.Coprime Z) ∧
      p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * Y + g) * Z =
        s ^ γ * D * Y * (s ^ γ * Z + h') := by
  obtain ⟨W, D, f, hW, hD, hf, hWd, eD, ef, c1, c2⟩ := ppdata hp.one_lt hu hα
  obtain ⟨V, Y, g, hV, hY, hg, hVd, eY, eg, c3, c4⟩ := ppdata hq.one_lt hm hb
  obtain ⟨H, Z, h', hH, hZ, hh, hHd, eZ, eh, c5, c6⟩ := ppdata hs.one_lt (by omega : 1 ≤ c + 1) hγ
  refine ⟨W, D, f, V, Y, g, H, Z, h', ⟨hW, hD, hf, hWd, eD, ef, c1, c2⟩,
    ⟨hV, hY, hg, hVd, eY, eg, c3, c4⟩, ⟨hH, hZ, hh, hHd, eZ, eh, c5, c6⟩, ?_⟩
  have hc := core_eq hp hq hs hpq hps hqs hu hm h
  have z1 : ((W * D + 1 : ℕ) : ℤ) = ((p ^ u : ℕ) : ℤ) := by rw [eD]
  have z2 : ((W * f + 1 : ℕ) : ℤ) = ((p ^ α : ℕ) : ℤ) := by rw [ef]
  have z3 : ((V * Y + 1 : ℕ) : ℤ) = ((q ^ m : ℕ) : ℤ) := by rw [eY]
  have z4 : ((V * g + 1 : ℕ) : ℤ) = ((q ^ b : ℕ) : ℤ) := by rw [eg]
  have z5 : ((H * Z + 1 : ℕ) : ℤ) = ((s ^ (c + 1) : ℕ) : ℤ) := by rw [eZ]
  have z6 : ((H * h' + 1 : ℕ) : ℤ) = ((s ^ γ : ℕ) : ℤ) := by rw [eh]
  push_cast at z1 z2 z3 z4 z5 z6
  rw [← z1, ← z2, ← z3, ← z4, ← z5, ← z6] at hc
  have hWVH : ((W : ℤ) * V * H) ≠ 0 := by positivity
  have : ((W : ℤ) * V * H) * (((W : ℤ) * f + 1) * ((V : ℤ) * g + 1) * (((W : ℤ) * f + 1) * D + f) *
      (((V : ℤ) * g + 1) * Y + g) * Z) = ((W : ℤ) * V * H) * (((H : ℤ) * h' + 1) * D * Y *
      (((H : ℤ) * h' + 1) * Z + h')) := by
    linear_combination hc
  have := mul_left_cancel₀ hWVH this
  rw [z2, z4, z6] at this
  exact_mod_cast this

end GuyB11
