import LeanProofs.GuyB11.TheoremB
import LeanProofs.GuyB11.Ratio

/-!
# Guy B11, ledger L14 (Fable round 3, Lemma T and Corollary T2)

* `lemmaT`: in a solution, let `P ≥ 5` be the largest prime of `x y` and suppose `v_P(y) < v_P(x)`.
  Then some `q^e ∥ y` has `q < P`, `e ≥ 2`, `P ∣ σ(q^e)` and `P < 2 q^e`.
* `primitive_no_equal_exponent`: in a primitive pair no prime has the same positive exponent on both
  sides.
* `T2_not_both_squarefree`: no primitive pair has both entries squarefree.

Deviation from the source in T2: when every prime of `x y` is at most 3, the source lists
`A(1), A(2), A(3), A(6)`; here that case is ledger L18 (`three_le_omega`), since `{2, 3}`-numbers
have `ω ≤ 2`.
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem IsSol.symm {x y : ℕ} (h : IsSol x y) : IsSol y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

theorem not_dvd_sigma_prime_pow {P b : ℕ} (hP : P.Prime) : ¬ P ∣ σ 1 (P ^ b) := by
  intro hd
  have h := sigma_pow_mul P b hP
  have h1 : P ∣ σ 1 (P ^ b) * (P - 1) := hd.mul_right _
  have h2 : P ∣ P ^ (b + 1) := dvd_pow_self P (by omega)
  rw [← h] at h2
  exact hP.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h2))

/-- Ledger L14, Lemma T. -/
theorem lemmaT {x y P : ℕ} (hs : IsSol x y) (hP : P.Prime) (hP5 : 5 ≤ P)
    (hmax : ∀ q, q.Prime → q ∣ x * y → q ≤ P) (hlt : y.factorization P < x.factorization P) :
    ∃ q e, q.Prime ∧ q < P ∧ 2 ≤ e ∧ y.factorization q = e ∧ P ∣ σ 1 (q ^ e) ∧ P < 2 * q ^ e := by
  obtain ⟨hx, hy, -, hA⟩ := hs
  set b := y.factorization P
  set y' := y / P ^ b
  have hy' : P ^ b * y' = y := Nat.ordProj_mul_ordCompl_eq_self y P
  have cop : P.Coprime y' := Nat.coprime_ordCompl hP hy.ne'
  have hy'0 : y' ≠ 0 := by intro h; rw [h, mul_zero] at hy'; omega
  -- P^(b+1) ∣ A y = P^b σ(P^b) y' σ(y')
  have hdx : P ^ (b + 1) ∣ A x := by
    have : P ^ (b + 1) ∣ x :=
      (Nat.pow_dvd_pow P hlt).trans ((Nat.Prime.pow_dvd_iff_le_factorization hP hx.ne').2 le_rfl)
    exact this.trans (Dvd.intro _ rfl)
  rw [hA, ← hy', A_mul_of_coprime (cop.pow_left b)] at hdx
  have hd1 : P ∣ σ 1 (P ^ b) * (y' * σ 1 y') := by
    have : P ^ b * P ∣ P ^ b * (σ 1 (P ^ b) * (y' * σ 1 y')) := by
      rw [← pow_succ]; simp only [A] at hdx; rw [show P ^ b * (σ 1 (P ^ b) * (y' * σ 1 y')) =
        P ^ b * σ 1 (P ^ b) * (y' * σ 1 y') by ring]; exact hdx
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hP.pos b) this
  have hd2 : P ∣ σ 1 y' := by
    rcases (Nat.Prime.dvd_mul hP).1 hd1 with h | h
    · exact absurd h (not_dvd_sigma_prime_pow hP)
    · rcases (Nat.Prime.dvd_mul hP).1 h with h' | h'
      · exact absurd h' ((Nat.Prime.coprime_iff_not_dvd hP).1 cop)
      · exact h'
  rw [mult_prod_subset isMultiplicative_sigma hy'0 (subset_refl _)] at hd2
  obtain ⟨q, hq, hPq⟩ := Prime.exists_mem_finset_dvd hP.prime hd2
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqy' := Nat.dvd_of_mem_primeFactors hq
  have hqP : q ≠ P := by
    rintro rfl; exact (Nat.Prime.coprime_iff_not_dvd hP).1 cop hqy'
  have hfac : y'.factorization q = y.factorization q := by
    simp only [y', b, Nat.factorization_ordCompl, Finsupp.erase_ne hqP]
  rw [hfac] at hPq
  set e := y.factorization q
  have hqy : q ∣ y := hqy'.trans ⟨P ^ b, by rw [← hy', mul_comm]⟩
  have hqltP : q < P := lt_of_le_of_ne (hmax q hqp (hqy.trans (dvd_mul_left y x))) hqP
  have he1 : 1 ≤ e := (Nat.Prime.dvd_iff_one_le_factorization hqp hy.ne').1 hqy
  have hPodd : P % 2 = 1 := (hP.eq_two_or_odd).resolve_left (by omega)
  have he2 : 2 ≤ e := by
    by_contra hc
    have he : e = 1 := by omega
    rw [he, pow_one, sigma_prime q hqp] at hPq
    have := Nat.le_of_dvd (by omega) hPq
    have hq' : q = P - 1 := by omega
    have h2 : 2 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).1 h2
    omega
  have hle : P ≤ 2 * q ^ e :=
    (Nat.le_of_dvd (sigma_pos_iff.2 (pow_pos hqp.pos e)) hPq).trans (sigma_prime_pow_le hqp)
  refine ⟨q, e, hqp, hqltP, he2, rfl, hPq, lt_of_le_of_ne hle ?_⟩
  intro h
  have : 2 ∣ P := ⟨q ^ e, h⟩
  omega

/-- In a primitive pair no prime has the same positive exponent in `x` and `y`. -/
theorem primitive_no_equal_exponent {x y p : ℕ} (hpr : Primitive x y) (hp : p.Prime)
    (hpos : 1 ≤ x.factorization p) (heq : x.factorization p = y.factorization p) : False := by
  obtain ⟨⟨hx, hy, -, hA⟩, hprim⟩ := hpr
  set a := x.factorization p
  have ex : p ^ a * (x / p ^ a) = x := Nat.ordProj_mul_ordCompl_eq_self x p
  have ey : p ^ a * (y / p ^ a) = y := by rw [heq]; exact Nat.ordProj_mul_ordCompl_eq_self y p
  have cx : (p ^ a).Coprime (x / p ^ a) := (Nat.coprime_ordCompl hp hx.ne').pow_left a
  have cy : (p ^ a).Coprime (y / p ^ a) := by
    rw [heq]; exact (Nat.coprime_ordCompl hp hy.ne').pow_left _
  apply hprim (p ^ a) (Nat.one_lt_pow (by omega) hp.one_lt) ⟨_, ex.symm⟩ ⟨_, ey.symm⟩
  rw [← ex, ← ey, A_mul_of_coprime cx, A_mul_of_coprime cy] at hA
  have hpos' : 0 < A (p ^ a) := by
    simp only [A]; exact Nat.mul_pos (pow_pos hp.pos _) (sigma_pos_iff.2 (pow_pos hp.pos _))
  exact Nat.eq_of_mul_eq_mul_left hpos' hA

/-- Ledger L14, Corollary T2: no primitive pair has both entries squarefree. -/
theorem T2_not_both_squarefree {x y : ℕ} (hpr : Primitive x y) :
    ¬ (Squarefree x ∧ Squarefree y) := by
  rintro ⟨sx, sy⟩
  have hs := hpr.1
  have ⟨hx, hy, hne, _⟩ := hs
  set S := (x * y).primeFactors
  have hxy : x * y ≠ 0 := by positivity
  by_cases hsmall : ∀ p ∈ S, p ≤ 3
  · -- all primes ≤ 3: ω ≤ 2, impossible by L18
    have hsub : S ⊆ {2, 3} := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have := hsmall p hp
      have := hpp.two_le
      interval_cases p <;> simp
    have h3 : 3 ≤ S.card := three_le_omega hs
    have := Finset.card_le_card hsub
    simp at this
    omega
  · push Not at hsmall
    obtain ⟨p0, hp0, hp03⟩ := hsmall
    have hne' : S.Nonempty := ⟨p0, hp0⟩
    set P := S.max' hne'
    have hPS : P ∈ S := S.max'_mem hne'
    have hP : P.Prime := Nat.prime_of_mem_primeFactors hPS
    have hP5 : 5 ≤ P := by
      have : p0 ≤ P := S.le_max' p0 hp0
      by_contra hc
      have : P = 4 := by omega
      rw [this] at hP; norm_num at hP
    have hmax : ∀ q, q.Prime → q ∣ x * y → q ≤ P := fun q hq hd =>
      S.le_max' q (Nat.mem_primeFactors.2 ⟨hq, hd, hxy⟩)
    have hPxy : P ∣ x * y := Nat.dvd_of_mem_primeFactors hPS
    have key : ∀ {u v : ℕ}, IsSol u v → Squarefree v →
        (∀ q, q.Prime → q ∣ u * v → q ≤ P) → v.factorization P < u.factorization P → False := by
      intro u v hsuv sv hm hlt
      obtain ⟨q, e, hq, -, he2, hfe, -, -⟩ := lemmaT hsuv hP hP5 hm hlt
      have := sv.natFactorization_le_one q
      omega
    rcases lt_trichotomy (y.factorization P) (x.factorization P) with h | h | h
    · exact key hs sy hmax h
    · rcases Nat.eq_zero_or_pos (x.factorization P) with h0 | h0
      · have hx0 : ¬ P ∣ x := fun hd =>
          by have := (Nat.Prime.dvd_iff_one_le_factorization hP hx.ne').1 hd; omega
        have hy0 : ¬ P ∣ y := fun hd =>
          by have := (Nat.Prime.dvd_iff_one_le_factorization hP hy.ne').1 hd; omega
        rcases (Nat.Prime.dvd_mul hP).1 hPxy with h' | h'
        · exact hx0 h'
        · exact hy0 h'
      · exact primitive_no_equal_exponent hpr hP h0 h.symm
    · exact key hs.symm sx (fun q hq hd => hmax q hq (by rwa [mul_comm])) h

end GuyB11
