import LeanProofs.GuyB11.Mersenne

/-!
# Guy B11, ledger L6 and L13

* `sigma_le_two_pow_omega`: `σ(n) ≤ 2^ω(n) n`.
* `L6_ratio_sq`: for every solution, `y^2 ≤ 2^ω(x) x^2`; so an unbounded ratio `y/x` needs unboundedly
  many primes in `x` (ledger L6, from Codex round 1). Also `I(x)/I(y) = (y/x)^2` (`L6_identity`).
* `reduce_to_primitive`: every solution is `d` times a primitive solution, so the ratio sets of all
  and of primitive solutions coincide (`ratio_sets_eq`), and infinitely many ratios give infinitely
  many primitive pairs (`primitive_infinite_of_ratios`), the unconditional half of L13 (Fable round 3).
  The other half needs ledger L2 (finitely many primitive pairs per ratio, by Evertse, Schlickewei and
  Schmidt, Ann. of Math. 155 (2002), Theorem 1.1); it enters as the hypothesis `hL2` of
  `primitive_infinite_iff`, cited and not formalised.
* `example_12_14` and `example_160_189`: the least Mersenne pair, and the coprime solution.
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem sigma_prime_pow_le {p v : ℕ} (hp : p.Prime) : σ 1 (p ^ v) ≤ 2 * p ^ v := by
  have h := sigma_pow_mul p v hp
  by_contra hc
  push Not at hc
  have hp2 := hp.two_le
  have : 2 * p ^ v * (p - 1) < σ 1 (p ^ v) * (p - 1) := Nat.mul_lt_mul_of_pos_right hc (by omega)
  have : p * p ^ v ≤ 2 * p ^ v * (p - 1) := by
    have : p ≤ 2 * (p - 1) := by omega
    calc p * p ^ v ≤ 2 * (p - 1) * p ^ v := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  rw [pow_succ] at h
  nlinarith

theorem sigma_le_two_pow_omega {n : ℕ} (hn : n ≠ 0) : σ 1 n ≤ 2 ^ n.primeFactors.card * n := by
  have hn' : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]; exact Nat.prod_factorization_pow_eq_self hn
  calc σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) :=
        mult_prod_subset isMultiplicative_sigma hn (subset_refl _)
    _ ≤ ∏ p ∈ n.primeFactors, (2 * p ^ n.factorization p) :=
        prod_le_prod' fun p hp => sigma_prime_pow_le (Nat.prime_of_mem_primeFactors hp)
    _ = 2 ^ n.primeFactors.card * n := by rw [prod_mul_distrib, prod_const, hn']

theorem le_sigma {n : ℕ} (hn : n ≠ 0) : n ≤ σ 1 n := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)

/-- Ledger L6: `(y/x)^2 ≤ 2^ω(x)`. -/
theorem L6_ratio_sq {x y : ℕ} (hs : IsSol x y) : y ^ 2 ≤ 2 ^ x.primeFactors.card * x ^ 2 := by
  obtain ⟨hx, hy, -, hA⟩ := hs
  simp only [A] at hA
  have h1 := le_sigma hy.ne'
  have h2 := sigma_le_two_pow_omega hx.ne'
  calc y ^ 2 = y * y := sq y
    _ ≤ y * σ 1 y := Nat.mul_le_mul_left _ h1
    _ = x * σ 1 x := hA.symm
    _ ≤ x * (2 ^ x.primeFactors.card * x) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- `I(x)/I(y) = (y/x)^2` for a solution. -/
theorem L6_identity {x y : ℕ} (hs : IsSol x y) :
    ((σ 1 x : ℚ) / x) / ((σ 1 y : ℚ) / y) = ((y : ℚ) / x) ^ 2 := by
  obtain ⟨hx, hy, -, hA⟩ := hs
  simp only [A] at hA
  have hA' : (x : ℚ) * σ 1 x = y * σ 1 y := by exact_mod_cast hA
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hσ : (σ 1 y : ℚ) ≠ 0 := by
    have := sigma_pos_iff (k := 1).2 hy; positivity
  rw [show (σ 1 x : ℚ) = y * σ 1 y / x by field_simp; linarith [hA']]
  field_simp

/-- Every solution is `d` times a primitive solution. -/
theorem reduce_to_primitive : ∀ x y : ℕ, IsSol x y →
    ∃ d, 0 < d ∧ d ∣ x ∧ d ∣ y ∧ Primitive (x / d) (y / d) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hs
    by_cases hp : Primitive x y
    · exact ⟨1, one_pos, one_dvd _, one_dvd _, by simpa using hp⟩
    · have : ∃ e, 1 < e ∧ e ∣ x ∧ e ∣ y ∧ A (x / e) = A (y / e) := by
        by_contra hne
        push Not at hne
        exact hp ⟨hs, fun e he hx hy => hne e he hx hy⟩
      obtain ⟨e, he, hex, hey, hA⟩ := this
      obtain ⟨hx, hy, hxy, -⟩ := hs
      have hs' : IsSol (x / e) (y / e) := by
        refine ⟨Nat.div_pos (Nat.le_of_dvd hx hex) (by omega),
          Nat.div_pos (Nat.le_of_dvd hy hey) (by omega), ?_, hA⟩
        intro h
        apply hxy
        rw [← Nat.div_mul_cancel hex, ← Nat.div_mul_cancel hey, h]
      obtain ⟨d, hd, hdx, hdy, hprim⟩ := ih (x / e) (Nat.div_lt_self hx he) (y / e) hs'
      refine ⟨e * d, by positivity, ?_, ?_, ?_⟩
      · rw [← Nat.div_mul_cancel hex, mul_comm e d]; exact Nat.mul_dvd_mul hdx dvd_rfl
      · rw [← Nat.div_mul_cancel hey, mul_comm e d]; exact Nat.mul_dvd_mul hdy dvd_rfl
      · rwa [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

/-- The ratio of a pair, as a rational. -/
def ratio (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / p.2

/-- Ledger L13, first half: the ratio sets of all and of primitive solutions coincide. -/
theorem ratio_sets_eq :
    ratio '' {p | IsSol p.1 p.2} = ratio '' {p | Primitive p.1 p.2} := by
  ext r
  constructor
  · rintro ⟨⟨x, y⟩, hs, rfl⟩
    obtain ⟨d, hd, hdx, hdy, hprim⟩ := reduce_to_primitive x y hs
    refine ⟨⟨x / d, y / d⟩, hprim, ?_⟩
    simp only [ratio]
    rw [Nat.cast_div hdx (by positivity), Nat.cast_div hdy (by positivity)]
    have : (d : ℚ) ≠ 0 := by positivity
    field_simp
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp.1, rfl⟩

/-- Infinitely many ratios give infinitely many primitive pairs. -/
theorem primitive_infinite_of_ratios (h : (ratio '' {p | IsSol p.1 p.2}).Infinite) :
    {p : ℕ × ℕ | Primitive p.1 p.2}.Infinite := by
  rw [ratio_sets_eq] at h
  exact fun hfin => h (hfin.image _)

/-- Ledger L13: given L2 (each ratio is taken by finitely many primitive pairs; cited, ESS),
infinitely many primitive pairs iff infinitely many ratios. -/
theorem primitive_infinite_iff
    (hL2 : ∀ r : ℚ, {p : ℕ × ℕ | Primitive p.1 p.2 ∧ ratio p = r}.Finite) :
    {p : ℕ × ℕ | Primitive p.1 p.2}.Infinite ↔ (ratio '' {p | IsSol p.1 p.2}).Infinite := by
  refine ⟨fun hinf hfin => hinf ?_, primitive_infinite_of_ratios⟩
  rw [ratio_sets_eq] at hfin
  have : {p : ℕ × ℕ | Primitive p.1 p.2} ⊆
      ⋃ r ∈ ratio '' {p | Primitive p.1 p.2}, {p : ℕ × ℕ | Primitive p.1 p.2 ∧ ratio p = r} := by
    intro p hp
    simp only [Set.mem_iUnion]
    exact ⟨ratio p, ⟨p, hp, rfl⟩, hp, rfl⟩
  exact (hfin.biUnion fun r _ => hL2 r).subset this

/-- The least Mersenne pair `(12, 14)` (`a = 2`, `b = 1`) is primitive. -/
theorem example_12_14 : Primitive 12 14 := by
  have := mersenne_primitive (a := 2) (b := 1) (by omega) (by norm_num) (by norm_num)
  norm_num at this
  exact this

/-- `(160, 189)` is a coprime solution: `A 160 = A 189 = 60480`. -/
theorem example_160_189 : IsSol 160 189 ∧ Nat.gcd 160 189 = 1 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num⟩
  have h1 : (160 : ℕ) = 2 ^ 5 * 5 := by norm_num
  have h2 : (189 : ℕ) = 3 ^ 3 * 7 := by norm_num
  rw [h1, h2, A_mul_of_coprime (by norm_num), A_mul_of_coprime (by norm_num)]
  simp only [A, sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow Nat.prime_three,
    sigma_prime 5 (by norm_num), sigma_prime 7 (by norm_num)]
  decide

end GuyB11
