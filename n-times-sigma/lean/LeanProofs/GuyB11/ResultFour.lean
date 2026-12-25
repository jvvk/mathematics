import LeanProofs.GuyB11.ResultThree

/-!
# Guy B11, ledger L29 (Codex round 10, Result 4): the valuation restriction

Under (13) `m ∣ b`, `c + 1 = γ`, `S ∣ F`, either the pair is Mersenne (via L28 when `b = m`) or
`b > m` and, with `r` the largest power of `q` dividing `D` and `w = p^gcd(u,α)`,
`3 Q (w - 1) < 5 r^2` and `3 Q P < 10 r^2` (that is, `r^2 > 3 Q max(w - 1, P/2) / 5`).

The proof follows the source: `T = Q B`, `D ∣ T`, `a = T/D`, `t = F/S`, `U = (S+1)/P = a t`,
`j = a t^2 - D` with `P j = t + f` and `U^2 - T = a j`; then `Q < U < 5Q/3`, `l = Q/r ∣ a`,
`min(r, l) ∣ j`, `r > l`, `t ≥ (w - 1) j`, and `2 t ≥ P j` except when `w = 2` and `j = 1`,
which forces `X = Q`.

Not formalised here: the third clause of (14) (`q ∤ w^2 - 1`) rests on a finite computation
(`order10.py`, `cross10.py`), which stays in the mutation-tested Python check; the
multiplicative-order restrictions are not formalised.
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- Ledger L29, valuation restriction (Codex round 10, Result 4). -/
theorem L29 {p q s u m α b γ c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hu : 1 ≤ u) (hm : 1 ≤ m) (hα : 1 ≤ α)
    (hb : 1 ≤ b) (hγ : 1 ≤ γ) (hmb : m ∣ b) (hcγ : c + 1 = γ)
    (hSF : s ^ γ * (p ^ Nat.gcd u α - 1) ∣ p ^ u * p ^ α - 1)
    (h : A (p ^ (u - 1 + α) * q ^ (m - 1 + b) * s ^ c) = A (p ^ (u - 1) * q ^ (m - 1) * s ^ (c + γ))) :
    (p = 2 ∧ m = 1 ∧ b = 1 ∧ c = 0 ∧ γ = 1 ∧ q = 2 ^ u - 1 ∧ s = 2 ^ (u + α) - 1) ∨
    (m < b ∧
      3 * q ^ b * (p ^ Nat.gcd u α - 1) <
        5 * (q ^ (((p ^ u - 1) / (p ^ Nat.gcd u α - 1)).factorization q)) ^ 2 ∧
      3 * q ^ b * p ^ α < 10 * (q ^ (((p ^ u - 1) / (p ^ Nat.gcd u α - 1)).factorization q)) ^ 2) := by
  obtain ⟨W, D, f, V, Y, g, H, Z, h', ⟨hW, hD, hf, hWd, eD, ef, cFD, cpD⟩,
    ⟨hV, hY, hg, hVd, eY, eg, cBY, cqY⟩, ⟨hH, hZ, hh, hHd, eZ, eh, cEZ, csZ⟩, heq⟩ :=
    setup10 hp hq hs hpq hps hqs hu hm hα hb hγ h
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hs2 := hs.two_le
  have hP2 : 2 ≤ p ^ α := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hQ2 : 2 ≤ q ^ b := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hS2 : 2 ≤ s ^ γ := le_trans hs2 (Nat.le_self_pow (by omega) s)
  have hX2 : 2 ≤ q ^ m := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have cPS : (p ^ α).Coprime (s ^ γ) := ((Nat.coprime_primes hp hs).2 hps).pow _ _
  have cPD : (p ^ α).Coprime D := Nat.Coprime.pow_left α cpD
  have cQS : (q ^ b).Coprime (s ^ γ) := ((Nat.coprime_primes hq hs).2 hqs).pow _ _
  have hDdef : (p ^ u - 1) / (p ^ Nat.gcd u α - 1) = D := by
    rw [← hWd]; exact Nat.div_eq_of_eq_mul_left (by omega) (by rw [mul_comm]; omega)
  rw [hDdef, ← hWd]
  -- the case b = m goes to L28
  rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hmb) with hbm | hbm
  · left
    subst hbm
    have hRS : p ^ α * q ^ m < s ^ γ := by
      have hY1 : Y = 1 := by
        rw [Nat.gcd_self] at hVd
        have : V * Y = V * 1 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hZ1 : Z = 1 := by
        rw [← hcγ, Nat.gcd_self] at hHd
        have : H * Z = H * 1 := by rw [hHd]; rw [hHd] at eZ eh; omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      subst hY1; subst hZ1
      have hh1 : h' ≤ 1 := by
        rw [← hcγ, Nat.gcd_self] at hHd
        rw [hHd, hcγ] at eh
        have : (s ^ γ - 1) * h' = (s ^ γ - 1) * 1 := by omega
        have := Nat.eq_of_mul_eq_mul_left (by omega) this
        omega
      have a1 : p ^ α * q ^ m * (p ^ α * D) * q ^ m < p ^ α * q ^ m * (p ^ α * D + f) * (q ^ m * 1 + g) := by
        have := Nat.mul_lt_mul'' (show p ^ α * D < p ^ α * D + f by omega)
          (show q ^ m < q ^ m * 1 + g by omega)
        nlinarith only [this, Nat.mul_pos (by omega : 0 < p ^ α) (by omega : 0 < q ^ m)]
      rw [mul_one] at heq
      rw [heq] at a1
      have a2 : (p ^ α * q ^ m) ^ 2 * D < s ^ γ * (s ^ γ + 1) * D := by
        have : s ^ γ * D * 1 * (s ^ γ * 1 + h') ≤ s ^ γ * (s ^ γ + 1) * D := by
          calc s ^ γ * D * 1 * (s ^ γ * 1 + h') = s ^ γ * (s ^ γ + h') * D := by ring
            _ ≤ s ^ γ * (s ^ γ + 1) * D :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        calc (p ^ α * q ^ m) ^ 2 * D = p ^ α * q ^ m * (p ^ α * D) * q ^ m := by ring
          _ < _ := a1
          _ ≤ _ := this
      have a3 := Nat.lt_of_mul_lt_mul_right a2
      have a4 : p ^ α * q ^ m ≤ s ^ γ := by
        by_contra hc
        push Not at hc
        have h6 := Nat.mul_le_mul (Nat.succ_le_of_lt hc) (Nat.succ_le_of_lt hc)
        generalize p ^ α * q ^ m = A at *
        generalize s ^ γ = B at *
        nlinarith only [h6, a3]
      rcases eq_or_lt_of_le a4 with h5 | h5
      · exfalso
        have : s ∣ p ^ α * q ^ m := h5 ▸ dvd_pow_self s (by omega)
        rcases (Nat.Prime.dvd_mul hs).1 this with h1 | h1
        · exact hps ((Nat.prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h1)).symm
        · exact hqs ((Nat.prime_dvd_prime_iff_eq hs hq).1 (hs.dvd_of_dvd_pow h1)).symm
      · exact h5
    have hPE : p ^ α * (s ^ (c + 1) - 1) ∣ s ^ (c + 1) * s ^ γ - 1 := by
      rw [hcγ]
      -- P ∣ S + 1
      have hY1 : Y = 1 := by
        rw [Nat.gcd_self] at hVd
        have : V * Y = V * 1 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hZ1 : Z = 1 := by
        rw [← hcγ, Nat.gcd_self] at hHd
        have : H * Z = H * 1 := by rw [hHd]; rw [hHd] at eZ eh; omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      subst hY1; subst hZ1
      have hP : p ^ α ∣ s ^ γ * 1 + h' := by
        have : p ^ α ∣ (s ^ γ * D * 1) * (s ^ γ * 1 + h') :=
          ⟨q ^ m * (p ^ α * D + f) * (q ^ m * 1 + g), by rw [← heq]; ring⟩
        exact (Nat.Coprime.mul_right (Nat.Coprime.mul_right cPS cPD) (Nat.coprime_one_right _)).dvd_of_dvd_mul_left this
      have hh1 : h' = 1 := by
        rw [← hcγ, Nat.gcd_self] at hHd
        rw [hHd, hcγ] at eh
        have : (s ^ γ - 1) * h' = (s ^ γ - 1) * 1 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      rw [hh1, mul_one] at hP
      obtain ⟨k, hk⟩ := hP
      exact ⟨k, by
        have : s ^ γ * s ^ γ - 1 = (s ^ γ + 1) * (s ^ γ - 1) := by
          obtain ⟨y, hy⟩ : ∃ y, s ^ γ = y + 1 := ⟨s ^ γ - 1, by omega⟩
          rw [hy, Nat.add_sub_cancel]; ring_nf; omega
        rw [this, hk]; ring⟩
    exact L28 hp hq hs hpq hps hqs hu hm hα hm hγ le_rfl ⟨1, by omega⟩
      (by rw [hcγ]; exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hRS) hPE h
  · right
    refine ⟨hbm, ?_⟩
    -- Y = 1, Z = 1, h = 1
    rw [Nat.gcd_eq_left hmb] at hVd
    have hY1 : Y = 1 := by
      have : V * Y = V * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rw [← hcγ, Nat.gcd_self] at hHd
    have hZ1 : Z = 1 := by
      have : H * Z = H * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hh1 : h' = 1 := by
      rw [hHd, hcγ] at eh
      have : (s ^ γ - 1) * h' = (s ^ γ - 1) * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    subst hY1; subst hZ1; subst hh1
    simp only [mul_one] at heq cBY
    -- S ∣ F
    have hSF' : s ^ γ ∣ p ^ α * D + f := by
      have e : p ^ u * p ^ α - 1 = W * (p ^ α * D + f) := by
        have : p ^ u * p ^ α = W * (p ^ α * D + f) + 1 := by
          rw [← eD, ← ef]; ring
        omega
      have hSF2 : W * s ^ γ ∣ W * (p ^ α * D + f) := by
        rw [mul_comm W, ← e, hWd]; exact hSF
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) hSF2
    have hXQ : q ^ m < q ^ b := Nat.pow_lt_pow_right hq.one_lt hbm
    have hb2 : 2 ≤ b := by omega
    have hQ4 : 4 ≤ q ^ b := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
        _ ≤ q ^ b := Nat.pow_le_pow_right hq.pos hb2
    -- facts about g
    have hgQ : g < q ^ b := by
      have : g ≤ V * g := Nat.le_mul_of_pos_left g (by omega)
      omega
    have hqB : ¬ q ∣ q ^ b + g := by
      intro hd
      have h1 : q ∣ g := (Nat.dvd_add_right (dvd_pow_self q (by omega))).1 hd
      have h2 : q ^ m * g = q ^ b + (g - 1) := by
        have : (q ^ m - 1) * g = q ^ m * g - g := by rw [Nat.sub_mul, one_mul]
        have : g ≤ q ^ m * g := Nat.le_mul_of_pos_left g (by omega)
        rw [hVd] at eg; omega
      have h3 : q ∣ g - 1 := by
        have : q ∣ q ^ m * g := dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) g
        rw [h2] at this
        exact (Nat.dvd_add_right (dvd_pow_self q (by omega))).1 this
      have : q ∣ g - (g - 1) := Nat.dvd_sub h1 h3
      rw [show g - (g - 1) = 1 by omega] at this
      exact hq.one_lt.ne' (Nat.dvd_one.1 this)
    -- D ∣ T, P ∣ S + 1
    have hDT : D ∣ q ^ b * (q ^ b + g) := by
      have c1 : D.Coprime (p ^ α * (p ^ α * D + f)) :=
        Nat.coprime_mul_iff_right.2 ⟨cPD.symm, cFD.symm⟩
      apply c1.dvd_of_dvd_mul_left
      exact ⟨s ^ γ * (s ^ γ + 1), by rw [show p ^ α * (p ^ α * D + f) * (q ^ b * (q ^ b + g)) =
        p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b + g) by ring, heq]; ring⟩
    have hPS : p ^ α ∣ s ^ γ + 1 := by
      have : p ^ α ∣ (s ^ γ * D) * (s ^ γ + 1) :=
        ⟨q ^ b * (p ^ α * D + f) * (q ^ b + g), by rw [← heq]; ring⟩
      exact (Nat.Coprime.mul_right cPS cPD).dvd_of_dvd_mul_left this
    have hwP : p ^ Nat.gcd u α ∣ p ^ α :=
      Nat.pow_dvd_pow p (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right u α))
    have hqodd : q = 2 → 3 ≤ p := fun hq2' => by
      rcases Nat.Prime.eq_two_or_odd hp with h1 | h1
      · exact absurd (h1.trans hq2'.symm) hpq
      · omega
    -- the q-part of D
    have hD0 : D ≠ 0 := by omega
    have hrD := Nat.ordProj_mul_ordCompl_eq_self D q
    have hqD'' := Nat.not_dvd_ordCompl hq hD0
    generalize hv : D.factorization q = v at hrD hqD'' ⊢
    generalize hD'' : D / q ^ v = D'' at hrD hqD''
    have hD''0 : 0 < D'' := by
      rcases Nat.eq_zero_or_pos D'' with h0 | h0
      · rw [h0, mul_zero] at hrD; omega
      · exact h0
    have hrB : (q ^ v).Coprime (q ^ b + g) := Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hq).2 hqB)
    have hvb : v ≤ b := by
      have : q ^ v ∣ q ^ b * (q ^ b + g) := (Dvd.intro D'' hrD).trans hDT
      have := hrB.dvd_of_dvd_mul_right this
      exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).1 this
    have hQrl : q ^ b = q ^ v * q ^ (b - v) := by rw [← pow_add]; congr 1; omega
    generalize hPg : p ^ α = P at *
    generalize hQg : q ^ b = Q at *
    generalize hSg : s ^ γ = S at *
    generalize hLg : p ^ u = L at *
    generalize hXg : q ^ m = X at *
    generalize hw : p ^ Nat.gcd u α = w at *
    generalize hr : q ^ v = r at *
    generalize hl : q ^ (b - v) = l at *
    -- a, t, U, j
    obtain ⟨a, ha⟩ := hDT
    obtain ⟨t, ht⟩ := hSF'
    obtain ⟨U, hU⟩ := hPS
    have hT : Q * (Q + g) = D * a := ha
    have hS0 : 0 < S := by omega
    have hP0 : 0 < P := by omega
    have hD0' : 0 < D := by omega
    have hUat : U = a * t := by
      have : P * S * D * U = P * S * D * (a * t) := by
        have e1 : P * Q * (P * D + f) * (Q + g) = P * (S * t) * (D * a) := by
          calc P * Q * (P * D + f) * (Q + g) = P * (P * D + f) * (Q * (Q + g)) := by ring
            _ = P * (S * t) * (D * a) := by rw [ht, hT]
        rw [heq, hU] at e1
        calc P * S * D * U = S * D * (P * U) := by ring
          _ = P * (S * t) * (D * a) := e1
          _ = P * S * D * (a * t) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hP0 hS0) hD0') this
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, mul_zero] at ht; omega
      · exact h0
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0, mul_zero] at hT
        have := Nat.mul_pos (by omega : 0 < Q) (by omega : 0 < Q + g)
        rw [hT] at this; exact absurd this (lt_irrefl 0)
      · exact h0
    have hPat : P * (a * t * t) = P * D + (f + t) := by
      have : P * U * t = S * t + t := by rw [← hU]; ring
      rw [hUat] at this; rw [← ht] at this; linarith only [this]
    have hDle : D ≤ a * t * t := by
      have : P * D ≤ P * (a * t * t) := by omega
      exact Nat.le_of_mul_le_mul_left this hP0
    obtain ⟨j, hj⟩ : ∃ j, a * t * t = D + j := ⟨a * t * t - D, by omega⟩
    have hPj : P * j = f + t := by rw [hj, mul_add] at hPat; omega
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, mul_zero] at hPj; omega
      · exact h0
    have hfP : f < P := by
      have : f ≤ W * f := Nat.le_mul_of_pos_left f (by omega)
      omega
    have hjt : j ≤ t := by
      have : P * j ≤ P * t := by
        have : f ≤ (P - 1) * t := le_trans (by omega) (Nat.le_mul_of_pos_right _ ht0)
        have : (P - 1) * t + t = P * t := by
          obtain ⟨P', hP'⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
          rw [hP', Nat.add_sub_cancel]; ring
        omega
      exact Nat.le_of_mul_le_mul_left this hP0
    have hUU : U * U = Q * (Q + g) + a * j := by
      rw [hT, hUat]; rw [show a * t * (a * t) = a * (a * t * t) by ring, hj]; ring
    -- Q < U < 5Q/3
    have hUQ : Q < U := by
      have : Q * Q < U * U := by nlinarith only [hUU, hg, mul_pos ha0 hj0]
      nlinarith only [this]
    have hU53 : 3 * U < 5 * Q := by
      by_contra hc; push Not at hc
      have h1 : a * j ≤ U := by rw [hUat]; exact Nat.mul_le_mul_left a hjt
      have h2 : Q * (Q + g) < 2 * Q * Q := by nlinarith only [hgQ, hQ4]
      nlinarith only [hc, h1, h2, hUU, hQ4]
    -- l ∣ a
    have hla : l ∣ a := by
      have e1 : r * (l * (Q + g)) = r * (D'' * a) := by
        rw [← mul_assoc, ← hQrl, hT, ← hrD]; ring
      have e2 := Nat.eq_of_mul_eq_mul_left (by rw [← hr]; positivity) e1
      have cl : l.Coprime D'' := by
        rw [← hl]; exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hqD'')
      exact cl.dvd_of_dvd_mul_left ⟨Q + g, by rw [← e2]⟩
    have hl0 : 0 < l := by rw [← hl]; positivity
    have hr0 : 0 < r := by rw [← hr]; positivity
    have hal : l ≤ a := Nat.le_of_dvd ha0 hla
    -- r ≠ 1
    have hv0 : v ≠ 0 := by
      intro hv0
      rw [hv0, pow_zero] at hr
      rw [← hr, one_mul] at hQrl
      have : Q ∣ U := by rw [hUat, hQrl]; exact dvd_mul_of_dvd_left hla t
      obtain ⟨k, hk⟩ := this
      have : 2 ≤ k := by
        by_contra hc; push Not at hc
        interval_cases k <;> omega
      nlinarith only [this, hk, hU53]
    -- min(r, l) ∣ j, and r > l
    have hjm : ∀ e, e ∣ a → e ∣ D → e ∣ j := fun e h1 h2 => by
      have : e ∣ a * t * t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 t) t
      rw [hj] at this
      exact (Nat.dvd_add_right h2).1 this
    have hlr : b - v < v := by
      by_contra hc; push Not at hc
      have hrl : r ∣ l := by rw [← hr, ← hl]; exact Nat.pow_dvd_pow q hc
      have hrj : r ∣ j := hjm r (hrl.trans hla) ⟨D'', by rw [← hrD]⟩
      have hjr : r ≤ j := Nat.le_of_dvd hj0 hrj
      have htr : P * (r - 1) + 1 ≤ t := by
        have : P * r ≤ P * j := Nat.mul_le_mul_left _ hjr
        have : P * (r - 1) + P = P * r := by
          obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rw [hr', Nat.add_sub_cancel]; ring
        omega
      have hUlt : l * t ≤ U := by rw [hUat]; exact Nat.mul_le_mul_right t hal
      have hQ : Q = r * l := hQrl
      rcases (show r = 2 ∨ 3 ≤ r by
        have : 2 ≤ r := by rw [← hr]; exact le_trans hq2 (Nat.le_self_pow hv0 q)
        omega) with hr2 | hr3
      · -- r = 2: q = 2 and P ≥ 3
        have hq2' : q = 2 := by
          have : q ∣ 2 := by rw [← hr2, ← hr]; exact dvd_pow_self q hv0
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this
        have hP3 : 3 ≤ P := by rw [← hPg]; exact le_trans (hqodd hq2') (Nat.le_self_pow (by omega) p)
        rw [hr2] at htr hQ
        have : l * 4 ≤ l * t := Nat.mul_le_mul_left l (by omega)
        omega
      · have h1 : 2 * (r - 1) ≤ P * (r - 1) := Nat.mul_le_mul_right (r - 1) hP2
        have ht' : 2 * r ≤ t + 1 := by omega
        have h2 : l * (2 * r) ≤ l * (t + 1) := Nat.mul_le_mul_left l ht'
        have e6 : l * (t + 1) = l * t + l := by ring
        have e7 : l * (2 * r) = 2 * (r * l) := by ring
        have h4 : 3 * l ≤ r * l := Nat.mul_le_mul_right l hr3
        omega
    have hlj : l ≤ j := by
      have hlr' : l ∣ r := by rw [← hr, ← hl]; exact Nat.pow_dvd_pow q hlr.le
      exact Nat.le_of_dvd hj0 (hjm l hla (hlr'.trans ⟨D'', by rw [← hrD]⟩))
    -- t ≥ W j
    have hwW : w = W + 1 := by omega
    have hPw : w ≤ P := Nat.le_of_dvd hP0 hwP
    have hPf : W ≤ P - f := by
      have : W * (P - f) = (W - 1) * P + 1 := by
        obtain ⟨W', hW'⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
        subst hW'
        have h4 : P - f = W' * f + 1 := by
          have : (W' + 1) * f = W' * f + f := by ring
          omega
        rw [h4, Nat.add_sub_cancel, ← ef]; ring
      have : W * W ≤ W * (P - f) := by
        rw [this]
        obtain ⟨W', hW'⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
        subst hW'
        rw [Nat.add_sub_cancel]
        calc (W' + 1) * (W' + 1) = W' * (W' + 2) + 1 := by ring
          _ ≤ W' * P + 1 := by
            have := Nat.mul_le_mul_left W' (show W' + 2 ≤ P by omega)
            omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have htW : W * j ≤ t := by
      have : (P - f) * j ≤ t := by
        have : f ≤ f * j := Nat.le_mul_of_pos_right f hj0
        have : (P - f) * j + f * j = P * j := by
          rw [← add_mul, Nat.sub_add_cancel hfP.le]
        omega
      exact le_trans (Nat.mul_le_mul_right j hPf) this
    -- 2 t ≥ P j, except W = j = 1
    have ht2 : P * j ≤ 2 * t := by
      by_cases hex : W = 1 ∧ j = 1
      · exfalso
        obtain ⟨hW1, hj1⟩ := hex
        subst hW1; subst hj1
        have ht1 : t = 1 := by omega
        subst ht1
        rw [mul_one] at hUat
        subst hUat
        rw [mul_one] at hUU
        -- Q ∣ U (U - 1), so U = Q + 1
        have hQd : Q ∣ U * (U - 1) := ⟨Q + g, by
          have : U * (U - 1) = U * U - U := by rw [Nat.mul_sub, mul_one]
          rw [this, hUU]; omega⟩
        have hQq : Q = q ^ b := hQg.symm
        have cU : ¬ (q ∣ U ∧ q ∣ U - 1) := fun ⟨h1, h2⟩ => by
          have : q ∣ U - (U - 1) := Nat.dvd_sub h1 h2
          rw [show U - (U - 1) = 1 by omega] at this
          exact hq.one_lt.ne' (Nat.dvd_one.1 this)
        have hQU : Q * (Q + g) = U * (U - 1) := by
          have : U * (U - 1) = U * U - U := by rw [Nat.mul_sub, mul_one]
          rw [this, hUU]; omega
        by_cases h1 : q ∣ U
        · have c1 : Q.Coprime (U - 1) := by
            rw [hQq]; exact Nat.Coprime.pow_left b
              ((Nat.Prime.coprime_iff_not_dvd hq).2 (fun h2 => cU ⟨h1, h2⟩))
          obtain ⟨k, hk⟩ := c1.dvd_of_dvd_mul_right hQd
          have : 2 ≤ k := by
            by_contra hc; push Not at hc
            interval_cases k <;> omega
          nlinarith only [this, hk, hU53]
        · have c1 : Q.Coprime U := by
            rw [hQq]; exact Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hq).2 h1)
          obtain ⟨k, hk⟩ := c1.dvd_of_dvd_mul_left hQd
          have hk1 : k = 1 := by
            rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h0 | h0 | h0
            · rw [h0, mul_zero] at hk; omega
            · exact h0
            · have := Nat.mul_le_mul_left Q h0
              omega
          rw [hk1, mul_one] at hk
          have hU1 : U = Q + 1 := by omega
          rw [hU1, Nat.add_sub_cancel, mul_comm (Q + 1)] at hQU
          have hg1 : g = 1 := by
            have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) hQU
            omega
          rw [hg1, mul_one, hVd] at eg
          omega
      · push Not at hex
        by_cases hW2 : 2 ≤ W
        · have : 2 * f < P := by
            have : 2 * f ≤ W * f := Nat.mul_le_mul_right f hW2
            omega
          have : P ≤ P * j := Nat.le_mul_of_pos_right P hj0
          omega
        · have hW1 : W = 1 := by omega
          have hj2 : 2 ≤ j := by have := hex hW1; omega
          have : 2 * P ≤ P * j := by nlinarith only [hj2]
          omega
    -- the bounds
    have hQ : Q = r * l := hQrl
    have hUl : l * t ≤ U := by rw [hUat]; exact Nat.mul_le_mul_right t hal
    constructor
    · have h1 : W * (l * l) ≤ t * l := by
        have := Nat.mul_le_mul_left W hlj
        nlinarith only [this, htW, hl0]
      have h2 : 3 * (W * (l * l)) < 5 * Q := by nlinarith only [h1, hUl, hU53]
      have h3 : 3 * Q * W * Q < 5 * r ^ 2 * Q := by
        rw [hQ] at h2 ⊢; nlinarith only [h2, hr0]
      exact Nat.lt_of_mul_lt_mul_right h3
    · have h1 : P * (l * l) ≤ 2 * (t * l) := by
        have := Nat.mul_le_mul_left P hlj
        nlinarith only [this, ht2, hl0]
      have h2 : 3 * (P * (l * l)) < 10 * Q := by nlinarith only [h1, hUl, hU53]
      have h3 : 3 * Q * P * Q < 10 * r ^ 2 * Q := by
        rw [hQ] at h2 ⊢; nlinarith only [h2, hr0]
      exact Nat.lt_of_mul_lt_mul_right h3

end GuyB11
