import Mathlib

/-!
# Guy B11: basic objects for `m σ(m) = n σ(n)`

`A n = n σ(n)`. A *solution* is a pair `x ≠ y` of positive integers with `A x = A y`; it is
*primitive* if no common divisor `d > 1` has `A (x/d) = A (y/d)`.
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- `A n = n σ(n)`. -/
def A (n : ℕ) : ℕ := n * σ 1 n

/-- A solution of `A x = A y` with `x ≠ y`, both positive. -/
def IsSol (x y : ℕ) : Prop := 0 < x ∧ 0 < y ∧ x ≠ y ∧ A x = A y

/-- A primitive solution: no common divisor `d > 1` with `A (x/d) = A (y/d)`. -/
def Primitive (x y : ℕ) : Prop :=
  IsSol x y ∧ ∀ d, 1 < d → d ∣ x → d ∣ y → A (x / d) ≠ A (y / d)

theorem A_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : A (m * n) = A m * A n := by
  unfold A
  rw [isMultiplicative_sigma.map_mul_of_coprime h]
  ring

theorem sigma_prime (p : ℕ) (hp : p.Prime) : σ 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at this
  rw [this]; simp [Finset.sum_range_succ, add_comm]

/-- `σ(p^e) (p - 1) + 1 = p^(e+1)`. -/
theorem sigma_pow_mul (p e : ℕ) (hp : p.Prime) : σ 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (e + 1)
  rwa [Nat.sub_add_cancel hp.one_lt.le] at h

theorem A_prime_pow_mono {p : ℕ} (hp : p.Prime) : StrictMono fun e => A (p ^ e) := by
  apply strictMono_nat_of_lt_succ
  intro e
  have h1 := sigma_pow_mul p e hp
  have h2 := sigma_pow_mul p (e + 1) hp
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hσ : σ 1 (p ^ e) < σ 1 (p ^ (e + 1)) := by
    by_contra hc
    push Not at hc
    have : σ 1 (p ^ (e + 1)) * (p - 1) ≤ σ 1 (p ^ e) * (p - 1) := Nat.mul_le_mul_right _ hc
    have : p ^ (e + 1) < p ^ (e + 1 + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  simp only [A]
  exact Nat.mul_lt_mul'' (Nat.pow_lt_pow_right hp.one_lt (by omega)) hσ

/-- A multiplicative function evaluated through any finite set of primes containing the support. -/
theorem mult_prod_subset {f : ArithmeticFunction ℕ} (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0)
    {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    f n = ∏ p ∈ S, f (p ^ n.factorization p) := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_subset hS
  intro p _ hp
  have : n.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
  rw [this, pow_zero, hf.map_one]

/-- For multiplicative `f`: `f x f y = f (gcd x y) f (lcm x y)`. -/
theorem mult_gcd_lcm {f : ArithmeticFunction ℕ} (hf : f.IsMultiplicative) {x y : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) : f x * f y = f (Nat.gcd x y) * f (Nat.lcm x y) := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  set S := (x * y).primeFactors
  have hg0 : Nat.gcd x y ≠ 0 := Nat.gcd_ne_zero_left hx
  have hl0 : Nat.lcm x y ≠ 0 := Nat.lcm_ne_zero hx hy
  have sx : x.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right x y) hxy
  have sy : y.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left y x) hxy
  have sg : (Nat.gcd x y).primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.gcd_dvd_left x y) hx).trans sx
  have sl : (Nat.lcm x y).primeFactors ⊆ S :=
    Nat.primeFactors_mono (Nat.lcm_dvd_mul x y) hxy
  rw [mult_prod_subset hf hx sx, mult_prod_subset hf hy sy, mult_prod_subset hf hg0 sg,
    mult_prod_subset hf hl0 sl, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [Nat.factorization_gcd hx hy, Nat.factorization_lcm hx hy]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  rcases le_total (x.factorization p) (y.factorization p) with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
  · rw [inf_eq_right.2 h, sup_eq_left.2 h, mul_comm]

end GuyB11
