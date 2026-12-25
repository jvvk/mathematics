import LeanProofs.GuyB11.TheoremA
import LeanProofs.GuyB11.TopPrime

/-!
# Guy B11, ledger L22 (Fable round 7, Theorem 7.1 and Corollary 7.2), in part

* `A_lt_of_dvd`, `sol_not_dvd`: in a solution neither entry divides the other, so each side has a prime
  with the larger exponent (the content of the split in 7.1(i)).
* `three_prime_exponents_differ`: with `ω(xy) = 3` every prime has different exponents (7.1(i)).
* `k_lt_two_sigma`: with `ω(xy) = 3`, `k < 2 σ(G)` (the part of 7.1(ii) used later; the source has
  `√15/2`). Via `prod_ineq`: `G σ(L) ∏(p-1) < L σ(G) ∏ p` over the primes of `xy`, a strict
  per-prime bound that needs no condition on the exponents, and `three_primes_bound`:
  `∏ p < 4 ∏ (p-1)`.
* `sigma_dvd_k`: if `y/G = s^γ` then `σ(s^(v_s x)) ∣ k` (7.1(iii), first part).
* `gcd_not_power_of_lone_prime`: with `ω(xy) = 3`, if `y/G` is a power of `s` then `G` is not
  (7.1(iv)).
* `cor72`: a prime power's partner has at least three other primes (Corollary 7.2). Deviation: the
  source routes this through the 2 + 1 split; here `gcd(x, s^d)` and `s^d / gcd` are powers of `s`
  directly, so 7.1(iv) applies at once.
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem A_lt_of_dvd {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : x ∣ y) (hne : x ≠ y) :
    A x < A y := by
  have hs := sigma_ratio_strict hx hd hne hy
  have hxy : x < y := lt_of_le_of_ne (Nat.le_of_dvd hy hd) hne
  have hσ : σ 1 x < σ 1 y := by
    by_contra hc; push Not at hc
    have : x * σ 1 y ≤ y * σ 1 x := Nat.mul_le_mul hxy.le hc
    omega
  exact Nat.mul_lt_mul'' hxy hσ

/-- In a solution neither entry divides the other. -/
theorem sol_not_dvd {x y : ℕ} (hs : IsSol x y) : ¬ x ∣ y := fun hd =>
  (A_lt_of_dvd hs.1 hs.2.1 hd hs.2.2.1).ne hs.2.2.2

/-- Each side of a solution has a prime with the larger exponent. -/
theorem exists_larger {x y : ℕ} (hs : IsSol x y) :
    ∃ p, p.Prime ∧ y.factorization p < x.factorization p := by
  have h := sol_not_dvd hs
  rw [← Nat.factorization_le_iff_dvd hs.1.ne' hs.2.1.ne', Finsupp.le_def] at h
  push Not at h
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_, hp⟩
  have : p ∈ x.factorization.support := Finsupp.mem_support_iff.2 (by omega)
  rw [Nat.support_factorization] at this
  exact Nat.prime_of_mem_primeFactors this

/-- Dividing out a prime power with equal exponents keeps a solution. -/
theorem cancel_prime_power {x y p : ℕ} (hs : IsSol x y) (hp : p.Prime)
    (heq : x.factorization p = y.factorization p) :
    IsSol (x / p ^ x.factorization p) (y / p ^ x.factorization p) := by
  obtain ⟨hx, hy, hne, hA⟩ := hs
  set a := x.factorization p
  have ex : p ^ a * (x / p ^ a) = x := Nat.ordProj_mul_ordCompl_eq_self x p
  have ey : p ^ a * (y / p ^ a) = y := by rw [heq]; exact Nat.ordProj_mul_ordCompl_eq_self y p
  have cx : (p ^ a).Coprime (x / p ^ a) := (Nat.coprime_ordCompl hp hx.ne').pow_left a
  have cy : (p ^ a).Coprime (y / p ^ a) := by
    rw [heq]; exact (Nat.coprime_ordCompl hp hy.ne').pow_left _
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (x / p ^ a) with h | h
    · rw [h, mul_zero] at ex; omega
    · exact h
  · rcases Nat.eq_zero_or_pos (y / p ^ a) with h | h
    · rw [h, mul_zero] at ey; omega
    · exact h
  · intro h; apply hne; rw [← ex, ← ey, h]
  · rw [← ex, ← ey, A_mul_of_coprime cx, A_mul_of_coprime cy] at hA
    have hpos' : 0 < A (p ^ a) := by
      simp only [A]; exact Nat.mul_pos hpa (sigma_pos_iff.2 hpa)
    exact Nat.eq_of_mul_eq_mul_left hpos' hA

/-- L22, 7.1(i): with `ω(xy) = 3` every prime of `xy` has different exponents in `x` and `y`. -/
theorem three_prime_exponents_differ {x y p : ℕ} (hs : IsSol x y)
    (h3 : (x * y).primeFactors.card = 3) (hp : p.Prime) (hpd : p ∣ x * y) :
    x.factorization p ≠ y.factorization p := by
  intro heq
  have hx := hs.1; have hy := hs.2.1
  have he : 1 ≤ x.factorization p := by
    by_contra h0; push Not at h0
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · have := (Nat.Prime.dvd_iff_one_le_factorization hp hx.ne').1 h; omega
    · have := (Nat.Prime.dvd_iff_one_le_factorization hp hy.ne').1 h; omega
  have hs' := cancel_prime_power hs hp heq
  have h3' := three_le_omega hs'
  set x' := x / p ^ x.factorization p
  set y' := y / p ^ x.factorization p
  have cx : p.Coprime x' := Nat.coprime_ordCompl hp hx.ne'
  have cy : p.Coprime y' := by
    simp only [y']; rw [heq]; exact Nat.coprime_ordCompl hp hy.ne'
  have hdx : x' ∣ x := Nat.ordCompl_dvd x p
  have hdy : y' ∣ y := by
    simp only [y']; rw [heq]; exact Nat.ordCompl_dvd y p
  have hxy0 : x * y ≠ 0 := by positivity
  have hsub : (x' * y').primeFactors ⊆ (x * y).primeFactors.erase p := by
    intro q hq
    have hq' := Nat.mem_primeFactors.1 hq
    rw [Finset.mem_erase]
    refine ⟨?_, Nat.mem_primeFactors.2 ⟨hq'.1, hq'.2.1.trans (Nat.mul_dvd_mul hdx hdy), hxy0⟩⟩
    rintro rfl
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 (cx.mul_right cy) hq'.2.1
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Nat.mem_primeFactors.2 ⟨hp, hpd, hxy0⟩), h3] at this
  omega

/-- `∏_{p ∈ S} p^(v_p n) = n` when the primes of `n` lie in `S`. -/
theorem prod_pow_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ n.factorization p = n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn, Nat.prod_factorization_eq_prod_primeFactors]
  symm
  apply Finset.prod_subset hS
  intro r _ hr
  have : n.factorization r = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hr
  simp [this]

theorem prime_pow_ineq {p g l : ℕ} (hp : p.Prime) :
    p ^ g * σ 1 (p ^ l) * (p - 1) < p ^ l * σ 1 (p ^ g) * p := by
  have h1 := sigma_pow_mul p l hp
  have h2 : p ^ g ≤ σ 1 (p ^ g) := le_sigma (pow_pos hp.pos g).ne'
  have h3 : σ 1 (p ^ l) * (p - 1) < p ^ l * p := by rw [← pow_succ]; omega
  calc p ^ g * σ 1 (p ^ l) * (p - 1) = p ^ g * (σ 1 (p ^ l) * (p - 1)) := by ring
    _ < p ^ g * (p ^ l * p) := Nat.mul_lt_mul_of_pos_left h3 (pow_pos hp.pos g)
    _ ≤ σ 1 (p ^ g) * (p ^ l * p) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

/-- `G σ(L) ∏ (p - 1) < L σ(G) ∏ p` over any nonempty set of primes containing those of `G`, `L`. -/
theorem prod_ineq {G L : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hne : S.Nonempty)
    (hG : G ≠ 0) (hL : L ≠ 0) (sG : G.primeFactors ⊆ S) (sL : L.primeFactors ⊆ S) :
    G * σ 1 L * ∏ p ∈ S, (p - 1) < L * σ 1 G * ∏ p ∈ S, p := by
  conv_lhs => rw [← prod_pow_subset hG sG, mult_prod_subset isMultiplicative_sigma hL sL,
    ← prod_mul_distrib, ← prod_mul_distrib]
  conv_rhs => rw [← prod_pow_subset hL sL, mult_prod_subset isMultiplicative_sigma hG sG,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply Finset.prod_lt_prod_of_nonempty₀ _ _ hne
  · intro p hp
    have hp' := hS p hp
    have : 0 < p - 1 := by have := hp'.two_le; omega
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hp'.pos _) (sigma_pos_iff.2 (pow_pos hp'.pos _))) this
  · intro p hp; exact prime_pow_ineq (hS p hp)

theorem tri_bound {a b c : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 5 ≤ c) :
    a * b * c < 4 * ((a - 1) * ((b - 1) * (c - 1))) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 5 := ⟨c - 5, by omega⟩
  simp only [show a' + 2 - 1 = a' + 1 by omega, show b' + 3 - 1 = b' + 2 by omega,
    show c' + 5 - 1 = c' + 4 by omega]
  nlinarith [Nat.zero_le (a' * b' * c'), Nat.zero_le (a' * b'), Nat.zero_le (a' * c'),
    Nat.zero_le (b' * c')]

theorem prime_cases {p : ℕ} (hp : p.Prime) : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have := hp.two_le
  rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rw [h] at hp; norm_num at hp
  · exact Or.inr (Or.inr h)

/-- For three distinct primes, `∏ p < 4 ∏ (p - 1)` (the source has `≤ 15/4`). -/
theorem three_primes_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h3 : S.card = 3) :
    ∏ p ∈ S, p < 4 * ∏ p ∈ S, (p - 1) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  have ha := hS a (by simp); have hb := hS b (by simp); have hc := hS c (by simp)
  rw [prod_insert (by simp [hab, hac]), prod_insert (by simp [hbc]), prod_singleton,
    prod_insert (by simp [hab, hac]), prod_insert (by simp [hbc]), prod_singleton]
  have a2 := ha.two_le; have b2 := hb.two_le; have c2 := hc.two_le
  rcases prime_cases ha with ra | ra | ra <;> rcases prime_cases hb with rb | rb | rb <;>
    rcases prime_cases hc with rc | rc | rc <;> subst_vars <;> (try omega)
  all_goals first
    | (have := tri_bound (a := a) (b := b) (c := c) (by omega) (by omega) (by omega); nlinarith)
    | (have := tri_bound (a := 2) (b := 3) (c := c) (by omega) (by omega) (by omega); nlinarith)
    | (have := tri_bound (a := 2) (b := 3) (c := b) (by omega) (by omega) (by omega); nlinarith)
    | (have := tri_bound (a := 2) (b := 3) (c := a) (by omega) (by omega) (by omega); nlinarith)
    | (have := tri_bound (a := 2) (b := c) (c := b) (by omega) (by omega) (by omega); nlinarith)
    | (have := tri_bound (a := 2) (b := a) (c := c) (by omega) (by omega) (by omega); nlinarith)
    | (have := tri_bound (a := 2) (b := a) (c := b) (by omega) (by omega) (by omega); nlinarith)

/-- L22, 7.1(ii) (upper bound in the form used): with `ω(xy) = 3`, `k < 2 σ(G)`. -/
theorem k_lt_two_sigma {x y k : ℕ} (hs : IsSol x y) (h3 : (x * y).primeFactors.card = 3)
    (hkx : σ 1 x = k * (y / Nat.gcd x y)) (hky : σ 1 y = k * (x / Nat.gcd x y)) :
    k < 2 * σ 1 (Nat.gcd x y) := by
  have hsq := thmA_sq hs hkx hky
  have hx := hs.1; have hy := hs.2.1
  set G := Nat.gcd x y
  set L := Nat.lcm x y
  set S := (x * y).primeFactors
  have hxy0 : x * y ≠ 0 := by positivity
  have hG : G ≠ 0 := (Nat.gcd_pos_of_pos_left y hx).ne'
  have hL0 : L ≠ 0 := (Nat.lcm_pos hx hy).ne'
  have sG : G.primeFactors ⊆ S :=
    Nat.primeFactors_mono ((Nat.gcd_dvd_left x y).trans (dvd_mul_right x y)) hxy0
  have sL : L.primeFactors ⊆ S := Nat.primeFactors_mono (Nat.lcm_dvd_mul x y) hxy0
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have P1 := prod_ineq hSp hne hG hL0 sG sL
  have P2 := three_primes_bound hSp h3
  have hq : 0 < ∏ p ∈ S, (p - 1) :=
    Finset.prod_pos fun p hp => by have := (hSp p hp).two_le; omega
  have P3 : G * σ 1 L < 4 * (L * σ 1 G) := by
    have : L * σ 1 G * ∏ p ∈ S, p ≤ L * σ 1 G * (4 * ∏ p ∈ S, (p - 1)) :=
      Nat.mul_le_mul_left _ P2.le
    have h4 : G * σ 1 L * ∏ p ∈ S, (p - 1) < 4 * (L * σ 1 G) * ∏ p ∈ S, (p - 1) := by
      calc _ < L * σ 1 G * ∏ p ∈ S, p := P1
        _ ≤ L * σ 1 G * (4 * ∏ p ∈ S, (p - 1)) := this
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right h4
  have hLe := lcm_eq (y := y) hx
  have h1 : k ^ 2 * L = σ 1 G * (G * σ 1 L) := by
    calc k ^ 2 * L = k ^ 2 * (G * (x / G) * (y / G)) := by rw [← hLe]
      _ = G * (k ^ 2 * ((x / G) * (y / G))) := by ring
      _ = G * (σ 1 G * σ 1 L) := by rw [hsq]
      _ = _ := by ring
  have hσG : 0 < σ 1 G := sigma_pos_iff.2 (Nat.pos_of_ne_zero hG)
  have h2 : k ^ 2 * L < (2 * σ 1 G) ^ 2 * L := by
    rw [h1]
    calc σ 1 G * (G * σ 1 L) < σ 1 G * (4 * (L * σ 1 G)) := Nat.mul_lt_mul_of_pos_left P3 hσG
      _ = _ := by ring
  have h3' := Nat.lt_of_mul_lt_mul_right h2
  exact (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 h3'

/-- L22, 7.1(iii) first part: if `y/G = s^γ` then `σ(s^(v_s x)) ∣ k`. -/
theorem sigma_dvd_k {x y k s γ : ℕ} (hx : 0 < x) (hsp : s.Prime)
    (hkx : σ 1 x = k * (y / Nat.gcd x y)) (hn : y / Nat.gcd x y = s ^ γ) :
    σ 1 (s ^ x.factorization s) ∣ k := by
  have ex : s ^ x.factorization s * (x / s ^ x.factorization s) = x :=
    Nat.ordProj_mul_ordCompl_eq_self x s
  have cx : (s ^ x.factorization s).Coprime (x / s ^ x.factorization s) :=
    (Nat.coprime_ordCompl hsp hx.ne').pow_left _
  have hσ : σ 1 x = σ 1 (s ^ x.factorization s) * σ 1 (x / s ^ x.factorization s) := by
    conv_lhs => rw [← ex]
    exact isMultiplicative_sigma.map_mul_of_coprime cx
  have hd : σ 1 (s ^ x.factorization s) ∣ k * s ^ γ := by
    rw [← hn, ← hkx, hσ]
    exact Dvd.intro _ rfl
  have cop : (σ 1 (s ^ x.factorization s)).Coprime (s ^ γ) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hsp]
    exact not_dvd_sigma_prime_pow hsp
  exact cop.dvd_of_dvd_mul_right hd

/-- L22, 7.1(iv): with `ω(xy) = 3`, if `y/G` is a power of `s` then `G` is not. -/
theorem gcd_not_power_of_lone_prime {x y s γ j : ℕ} (hs : IsSol x y)
    (h3 : (x * y).primeFactors.card = 3) (hsp : s.Prime) (hn : y / Nat.gcd x y = s ^ γ)
    (hG : Nat.gcd x y = s ^ j) : False := by
  obtain ⟨k, hkx, hky⟩ := thmA_int hs
  have hlow := thmA_lower hs hkx hky
  have hup := k_lt_two_sigma hs h3 hkx hky
  have hx := hs.1; have hy := hs.2.1
  have hd := sigma_dvd_k hx hsp hkx hn
  -- `v_s(x) = j`
  have hγ : 1 ≤ γ := by
    by_contra h0; push Not at h0
    have : γ = 0 := by omega
    rw [this, pow_zero] at hn
    have hyG : y = Nat.gcd x y := by
      have := Nat.div_mul_cancel (Nat.gcd_dvd_right x y); rw [hn, one_mul] at this; exact this.symm
    exact sol_not_dvd hs.symm (by rw [hyG]; exact Nat.gcd_dvd_left x y)
  have cop : (x / Nat.gcd x y).Coprime (y / Nat.gcd x y) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left y hx)
  have hsm : ¬ s ∣ x / Nat.gcd x y := by
    intro h
    have h' : s ∣ y / Nat.gcd x y := by rw [hn]; exact dvd_pow_self s (by omega)
    have := Nat.dvd_gcd h h'
    rw [Nat.Coprime.gcd_eq_one cop] at this
    exact hsp.one_lt.ne' (Nat.dvd_one.1 this)
  have hm0 : x / Nat.gcd x y ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    rw [h0, mul_zero] at this; omega
  have hvx : x.factorization s = j := by
    have ex : x = Nat.gcd x y * (x / Nat.gcd x y) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
    rw [ex, Nat.factorization_mul (by rw [hG]; exact pow_ne_zero _ hsp.ne_zero) hm0,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hsm, hG,
      hsp.factorization_pow, Finsupp.single_eq_same, add_zero]
  rw [hvx, ← hG] at hd
  obtain ⟨c, rfl⟩ := hd
  rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with h | h | h
  · subst h; omega
  · subst h; omega
  · have : σ 1 (Nat.gcd x y) * 2 ≤ σ 1 (Nat.gcd x y) * c := Nat.mul_le_mul_left _ h
    omega

/-- L22, Corollary 7.2: a prime power's partner has at least three primes besides `s`. -/
theorem cor72 {s d x : ℕ} (hsp : s.Prime) (hs : IsSol (s ^ d) x) :
    3 ≤ (x.primeFactors.erase s).card := by
  have hx := hs.2.1
  have hd : 1 ≤ d := by
    by_contra h0
    have : d = 0 := by omega
    subst this
    obtain ⟨-, -, hne, hA⟩ := hs
    simp only [pow_zero, A, sigma_one_apply, Nat.divisors_one, sum_singleton, one_mul] at hA
    exact hne (Nat.eq_one_of_mul_eq_one_right hA.symm).symm
  have hpf : (s ^ d * x).primeFactors = insert s (x.primeFactors.erase s) := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hsp.ne_zero) hx.ne', Nat.primeFactors_prime_pow (by omega) hsp]
    ext q; simp only [mem_union, mem_singleton, mem_insert, mem_erase]; tauto
  have hcard : (s ^ d * x).primeFactors.card = (x.primeFactors.erase s).card + 1 := by
    rw [hpf, card_insert_of_notMem (by simp)]
  have h3 := three_le_omega hs
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj, hG⟩ := (Nat.dvd_prime_pow hsp).1 (Nat.gcd_dvd_right x (s ^ d))
  have hn : s ^ d / Nat.gcd x (s ^ d) = s ^ (d - j) := by rw [hG, Nat.pow_div hj hsp.pos]
  have h3' : (x * s ^ d).primeFactors.card = 3 := by rw [mul_comm]; omega
  exact gcd_not_power_of_lone_prime hs.symm h3' hsp hn hG

end GuyB11
