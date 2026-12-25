import LeanProofs.GuyB11.Basic

/-!
# Guy B11: the Mersenne pairs and ledger L1

* `mersenne_sol`: if `r = 2^(b+1) - 1` and `s = 2^(a+1) - 1` are prime then `A (2^a r) = A (2^b s)`
  (Noppakaew and Pongsriiam, J. Integer Seq. 2023, Example 3.1).
* `L1_converse`: for primes `p`, `r ≠ p`, `s ≠ p` and `a > b`, `A (p^a r) = A (p^b s)` forces
  `p = 2`, `r = 2^(b+1) - 1`, `s = 2^(a+1) - 1` (Codex round 1, Proposition "exact elementary
  restriction"; the proof below follows it step by step: `s > h r`, `s ∣ h L - 1`, `h ∣ s + 1`,
  `k = r + 1`, then parity).
* `mersenne_primitive`: every such pair is primitive (from `L1_converse`, as in the source).
-/

namespace GuyB11

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem two_pow_sub_one_odd (n : ℕ) (hn : 1 ≤ n) : (2 ^ n - 1) % 2 = 1 := by
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

theorem coprime_two_pow_of_odd {r : ℕ} (a : ℕ) (hr : r % 2 = 1) : (2 ^ a).Coprime r := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_two_left]
  exact Nat.odd_iff.2 hr

/-- The Mersenne pairs are solutions. -/
theorem mersenne_sol {a b : ℕ} (hr : (2 ^ (b + 1) - 1).Prime) (hs : (2 ^ (a + 1) - 1).Prime) :
    A (2 ^ a * (2 ^ (b + 1) - 1)) = A (2 ^ b * (2 ^ (a + 1) - 1)) := by
  rw [A_mul_of_coprime (coprime_two_pow_of_odd a (two_pow_sub_one_odd _ (by omega))),
    A_mul_of_coprime (coprime_two_pow_of_odd b (two_pow_sub_one_odd _ (by omega)))]
  have ha := sigma_pow_mul 2 a Nat.prime_two
  have hb := sigma_pow_mul 2 b Nat.prime_two
  have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
  simp only [A, sigma_prime _ hr, sigma_prime _ hs]
  norm_num at ha hb
  have ea : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by omega
  have eb : σ 1 (2 ^ b) = 2 ^ (b + 1) - 1 := by omega
  rw [ea, eb, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, pow_succ, pow_succ]
  ring

theorem L1_core1 {g U r s : ℕ} (hg : 1 ≤ g) (hU : 1 ≤ U) (hr : 1 ≤ r)
    (E : (g + 1) * r * (r + 1) * ((g + 1) * U + g) = s * (s + 1) * U) : (g + 1) * r < s := by
  by_contra hc
  push Not at hc
  have h1 : s * (s + 1) * U ≤ ((g + 1) * r) * ((g + 1) * r + 1) * U :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (by omega))
  have h2 : 0 < (g + 1) * r * (g * U + g * (r + 1)) := by positivity
  nlinarith

theorem L1_core2 {g U r s k : ℕ} (hg : 1 ≤ g) (hU : 1 ≤ U) (hr : 1 ≤ r)
    (E : (g + 1) * r * (r + 1) * ((g + 1) * U + g) = s * (s + 1) * U)
    (hlt : (g + 1) * r < s) (hsT : s ≤ (g + 1) * U + g) (hk : s + 1 = (g + 1) * k) :
    r = U ∧ s = (g + 1) * U + g := by
  have rU : r ≤ U := by
    by_contra hc; push Not at hc
    have : (g + 1) * (U + 1) ≤ (g + 1) * r := Nat.mul_le_mul_left _ hc
    nlinarith
  have hkr : r < k := by
    by_contra hc; push Not at hc
    have : (g + 1) * k ≤ (g + 1) * r := Nat.mul_le_mul_left _ hc
    omega
  have E2 : r * (r + 1) * ((g + 1) * U + g) = s * k * U := by
    have : (g + 1) * (r * (r + 1) * ((g + 1) * U + g)) = (g + 1) * (s * k * U) := by
      have : (g + 1) * (s * k * U) = s * ((g + 1) * k) * U := by ring
      rw [this, ← hk, ← E]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hk1 : k = r + 1 := by
    by_contra hc
    have hk2 : r + 2 ≤ k := by omega
    have lhs : r * (r + 1) * ((g + 1) * U + g) ≤ U * ((r + 1) * ((g + 1) * r + g)) := by
      have : r * g ≤ U * g := Nat.mul_le_mul_right _ rU
      nlinarith
    have hs' : (g + 1) * (r + 2) ≤ s + 1 := by rw [hk]; exact Nat.mul_le_mul_left _ hk2
    have h3 : (r + 1) * ((g + 1) * r + g) < s * k := by
      have : (g + 1) * r + g < s := by nlinarith
      calc (r + 1) * ((g + 1) * r + g) < k * s := Nat.mul_lt_mul'' (by omega) this
        _ = s * k := by ring
    have : U * ((r + 1) * ((g + 1) * r + g)) < U * (s * k) := Nat.mul_lt_mul_of_pos_left h3 (by omega)
    nlinarith
  subst hk1
  have hs : s = (g + 1) * r + g := by
    have : s + 1 = (g + 1) * r + g + 1 := by rw [hk]; ring
    omega
  subst hs
  have e4 : (r + 1) * (g * r) = (r + 1) * (g * U) := by nlinarith
  have e5 := Nat.eq_of_mul_eq_mul_left (by omega) e4
  have e6 : r = U := Nat.eq_of_mul_eq_mul_left (by omega) e5
  exact ⟨e6, by rw [e6]⟩

/-- Ledger L1, the converse: the Mersenne shape is the only one of the form `p^a r`, `p^b s`. -/
theorem L1_converse {p r s a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hrp : r ≠ p)
    (hsp : s ≠ p) (hab : b < a) (h : A (p ^ a * r) = A (p ^ b * s)) :
    p = 2 ∧ r = 2 ^ (b + 1) - 1 ∧ s = 2 ^ (a + 1) - 1 := by
  have cpr : p.Coprime r := (Nat.coprime_primes hp hr).2 hrp.symm
  have cps : p.Coprime s := (Nat.coprime_primes hp hs).2 hsp.symm
  rw [A_mul_of_coprime (cpr.pow_left a), A_mul_of_coprime (cps.pow_left b)] at h
  simp only [A, sigma_prime _ hr, sigma_prime _ hs] at h
  obtain ⟨e, rfl⟩ : ∃ e, a = b + e := ⟨a - b, by omega⟩
  have hTa := sigma_pow_mul p (b + e) hp
  have hUb := sigma_pow_mul p b hp
  generalize σ 1 (p ^ (b + e)) = Sa at h hTa
  generalize σ 1 (p ^ b) = Sb at h hUb
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  have hpe : 2 ≤ p ^ e := le_trans hp2 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega))
  obtain ⟨g, hg⟩ : ∃ g, p ^ e = g + 1 := ⟨p ^ e - 1, by omega⟩
  have hpL : 2 ≤ p ^ (b + 1) := le_trans hp2 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (b + 1) := Nat.pow_le_pow_right hp.pos (by omega))
  -- `U = σ(p^b)(p-1) = p^(b+1) - 1`, `T = σ(p^a)(p-1) = (g+1)U + g`
  have hU0 : 1 ≤ Sb * (p - 1) := by omega
  have hT : Sa * (p - 1) = (g + 1) * (Sb * (p - 1)) + g := by
    have : Sa * (p - 1) + 1 = (g + 1) * (Sb * (p - 1) + 1) := by
      rw [hTa, hUb, ← hg, ← pow_add]; ring_nf
    linarith
  have hpb : 0 < p ^ b := pow_pos hp.pos b
  have E : (g + 1) * r * (r + 1) * ((g + 1) * (Sb * (p - 1)) + g) =
      s * (s + 1) * (Sb * (p - 1)) := by
    have h' : p ^ b * ((g + 1) * Sa * (r * (r + 1))) = p ^ b * (Sb * (s * (s + 1))) := by
      calc p ^ b * ((g + 1) * Sa * (r * (r + 1))) = p ^ (b + e) * Sa * (r * (r + 1)) := by
            rw [← hg, pow_add]; ring
        _ = p ^ b * Sb * (s * (s + 1)) := h
        _ = p ^ b * (Sb * (s * (s + 1))) := by ring
    have h2 := Nat.eq_of_mul_eq_mul_left hpb h'
    rw [← hT]
    calc (g + 1) * r * (r + 1) * (Sa * (p - 1)) = (g + 1) * Sa * (r * (r + 1)) * (p - 1) := by ring
      _ = Sb * (s * (s + 1)) * (p - 1) := by rw [h2]
      _ = s * (s + 1) * (Sb * (p - 1)) := by ring
  generalize hUdef : Sb * (p - 1) = U at E hT hU0
  generalize hTdef : Sa * (p - 1) = T at hT
  have hg1 : 1 ≤ g := by omega
  have step1 := L1_core1 hg1 hU0 (by omega) E
  have hrr : r + 1 < s := by nlinarith
  -- `s ∣ T`
  have sT : s ∣ (g + 1) * U + g := by
    have hd : s ∣ (g + 1) * r * (r + 1) * ((g + 1) * U + g) := by
      rw [E]; exact ⟨(s + 1) * U, by ring⟩
    rcases (Nat.Prime.dvd_mul hs).1 hd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hs).1 h1 with h2 | h2
      · rcases (Nat.Prime.dvd_mul hs).1 h2 with h3 | h3
        · rw [← hg] at h3
          exact absurd ((Nat.prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h3)) hsp
        · have := (Nat.prime_dvd_prime_iff_eq hs hr).1 h3; omega
      · have := Nat.le_of_dvd (by omega) h2; omega
    · exact h1
  have sleT := Nat.le_of_dvd (by omega) sT
  -- `p^e ∣ s + 1`
  have cpU : p.Coprime U := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h1 : p ∣ U + 1 := by rw [← hUdef, hUb]; exact dvd_pow_self p (by omega)
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right hd).1 h1))
  have hds : g + 1 ∣ s + 1 := by
    rw [← hg]
    have hd : p ^ e ∣ s * (s + 1) * U := by
      rw [hg, ← E]; exact ⟨r * (r + 1) * ((g + 1) * U + g), by ring⟩
    exact (cps.pow_left e).dvd_of_dvd_mul_left ((cpU.pow_left e).dvd_of_dvd_mul_right hd)
  obtain ⟨k, hk⟩ := hds
  obtain ⟨hrU, hsT⟩ := L1_core2 hg1 hU0 (by omega) E step1 sleT hk
  have hr' : r = p ^ (b + 1) - 1 := by omega
  have hs' : s = p ^ (b + e + 1) - 1 := by
    have : (g + 1) * U + g + 1 = p ^ (b + e + 1) := by
      rw [← hT, ← hTdef, hTa]
    omega
  by_cases hp2' : p = 2
  · subst hp2'
    exact ⟨rfl, hr', hs'⟩
  · exfalso
    have hpodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2'
    have hPodd : (p ^ (b + e + 1)) % 2 = 1 := by
      rw [Nat.pow_mod, hpodd, one_pow]; rfl
    have h2s : 2 ∣ s := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).1 h2s
    have : 2 ≤ (g + 1) * U := Nat.mul_le_mul (show 2 ≤ g + 1 by omega) hU0
    omega

/-- Ledger L1, second half: every Mersenne pair is primitive. -/
theorem mersenne_primitive {a b : ℕ} (hab : b < a) (hr : (2 ^ (b + 1) - 1).Prime)
    (hs : (2 ^ (a + 1) - 1).Prime) :
    Primitive (2 ^ a * (2 ^ (b + 1) - 1)) (2 ^ b * (2 ^ (a + 1) - 1)) := by
  set r := 2 ^ (b + 1) - 1 with hrdef
  set s := 2 ^ (a + 1) - 1 with hsdef
  have hro := two_pow_sub_one_odd (b + 1) (by omega)
  have hso := two_pow_sub_one_odd (a + 1) (by omega)
  have hrs : r < s := by
    have : 2 ^ (b + 1) < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hr2 : r ≠ 2 := by omega
  have hs2 : s ≠ 2 := by omega
  refine ⟨⟨Nat.mul_pos (by positivity) hr.pos, Nat.mul_pos (by positivity) hs.pos, ?_,
    mersenne_sol hr hs⟩, ?_⟩
  · intro heq
    obtain ⟨e, rfl⟩ : ∃ e, a = b + e + 1 := ⟨a - b - 1, by omega⟩
    have : 2 ^ b * (2 ^ (e + 1) * r) = 2 ^ b * s := by rw [← heq, pow_add, pow_add]; ring
    have := Nat.eq_of_mul_eq_mul_left (by positivity) this
    have : s % 2 = 0 := by rw [← this, pow_succ]; simp [Nat.mul_mod]
    omega
  · intro d hd hdx hdy hA
    have cds : d.Coprime s := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hs]
      intro hsd
      rcases (Nat.Prime.dvd_mul hs).1 (hsd.trans hdx) with h1 | h1
      · exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).1 (hs.dvd_of_dvd_pow h1))
      · have := (Nat.prime_dvd_prime_iff_eq hs hr).1 h1; omega
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (cds.dvd_of_dvd_mul_right hdy)
    have hj1 : 1 ≤ j := by
      by_contra h0; push Not at h0
      interval_cases j; simp at hd
    have ex : 2 ^ a * r / 2 ^ j = 2 ^ (a - j) * r := by
      rw [show 2 ^ a = 2 ^ j * 2 ^ (a - j) by rw [← pow_add]; congr 1; omega, mul_assoc,
        Nat.mul_div_cancel_left _ (by positivity)]
    have ey : 2 ^ b * s / 2 ^ j = 2 ^ (b - j) * s := by
      rw [show 2 ^ b = 2 ^ j * 2 ^ (b - j) by rw [← pow_add]; congr 1; omega, mul_assoc,
        Nat.mul_div_cancel_left _ (by positivity)]
    rw [ex, ey] at hA
    obtain ⟨-, h1, -⟩ := L1_converse Nat.prime_two hr hs hr2 hs2 (by omega) hA
    have : 2 ^ (b - j + 1) < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have : 1 ≤ 2 ^ (b - j + 1) := Nat.one_le_two_pow
    omega

end GuyB11
