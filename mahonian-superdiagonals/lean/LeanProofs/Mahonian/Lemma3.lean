import LeanProofs.Mahonian.Main

/-!
# Lemma 3 of the note, proved directly

The note obtains Lemma 3 from Lagrange inversion for Laurent series (Gessel 2016, Theorem 2.1.1).
This file proves the same statement, in the Laurent-free form `H3 i` used by `main`, without
Lagrange inversion.

Extend `A` to every integer first argument: `Aint n k = [q^k] F(q) (1-q)^{-n}`, so that
`Aint n k = A(n,k)` for `n ≥ 0` and `Aint (-r) k = A(-r,k)` (`Aneg r k`) for `r ≥ 1`.
Since `(1-q)^{-(n-1)} = (1-q)^{-n} (1-q)`, Pascal's rule
`Aint (n-1) (k+1) = Aint n (k+1) - Aint n k` holds for every integer `n`.

For every integer `i` put `M_i = ∑_{N ≥ 0} Aint (N-i) N x^N`. For `i ≥ 0` this is the left side
of `H3 i` (the terms with `N < i` are the corrections `A(-r,i-r) x^{i-r}`), and `M_0 = S_0`.
Pascal's rule gives `M_{i+1} = M_i - x M_{i-1}` for every integer `i`.

Let `w = x C(x)` and `u = 1 - w = C^{-1}`, so that `w u = x`. Then `K_i = M_{i+1} - u M_i`
satisfies `K_i = w K_{i-1}`, hence `K_0 = w^j K_{-j}` for every `j ≥ 0`. As `x` divides `w`,
`x^j` divides `K_0` for every `j`, so `K_0 = 0`. Then `K_i = 0` for all `i ≥ 0`, that is
`M_{i+1} = u M_i`, and `M_i = u^i S_0`: this is `H3 i`.

The negative indices `M_{-j}` (the subdiagonals) are what select the root `u` of
`z^2 - z + x = 0`; the other root `w` also satisfies the recurrence.
-/

set_option linter.style.longLine false

open PowerSeries

namespace Mahonian

noncomputable section

/-- `F(q) (1-q)^{-n}` for every integer `n`. -/
def Ser : ℤ → PowerSeries ℤ
  | Int.ofNat m => F * geom ^ m
  | Int.negSucc m => F * (1 - X) ^ (m + 1)

/-- `Aint n k = [q^k] F(q) (1-q)^{-n}` for every integer `n`. -/
def Aint (n : ℤ) (k : ℕ) : ℤ := coeff k (Ser n)

lemma Aint_ofNat (m k : ℕ) : Aint (m : ℤ) k = A m k := rfl

lemma Aint_negSucc (m k : ℕ) : Aint (Int.negSucc m) k = Aneg (m + 1) k := rfl

/-- `(1-q)^{-(n-1)} = (1-q)^{-n} (1-q)`. -/
lemma Ser_sub_one (n : ℤ) : Ser (n - 1) = Ser n * (1 - X) := by
  rcases n with (_ | m) | m
  · change Ser (Int.negSucc 0) = Ser (Int.ofNat 0) * (1 - X)
    simp [Ser]
  · have h : (Int.ofNat (m + 1) : ℤ) - 1 = Int.ofNat m := by simp
    rw [h]
    simp only [Ser]
    rw [pow_succ, mul_assoc, mul_assoc, geom_mul_one_sub, mul_one]
  · have h : Int.negSucc m - 1 = Int.negSucc (m + 1) := by simp [Int.negSucc_eq]; ring
    rw [h]
    simp only [Ser]
    rw [pow_succ, mul_assoc]

lemma coeff_zero_mul_one_sub (P : PowerSeries ℤ) : coeff 0 (P * (1 - X)) = coeff 0 P := by
  simp [mul_sub]

lemma coeff_succ_mul_one_sub (P : PowerSeries ℤ) (k : ℕ) :
    coeff (k + 1) (P * (1 - X)) = coeff (k + 1) P - coeff k P := by
  rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X]

/-- Pascal's rule, constant term. -/
lemma Aint_pascal_zero (n : ℤ) : Aint (n - 1) 0 = Aint n 0 := by
  rw [Aint, Ser_sub_one, coeff_zero_mul_one_sub, Aint]

/-- Pascal's rule: `Aint (n-1) (k+1) = Aint n (k+1) - Aint n k` for every integer `n`. -/
lemma Aint_pascal (n : ℤ) (k : ℕ) : Aint (n - 1) (k + 1) = Aint n (k + 1) - Aint n k := by
  rw [Aint, Ser_sub_one, coeff_succ_mul_one_sub, Aint, Aint]

/-- `M_i = ∑_N Aint (N-i) N x^N`, for every integer `i`. -/
def M (i : ℤ) : PowerSeries ℤ := mk fun N => Aint ((N : ℤ) - i) N

/-- The three-term recurrence `M_{i+1} = M_i - x M_{i-1}`. -/
lemma M_rec (i : ℤ) : M (i + 1) = M i - X * M (i - 1) := by
  ext N
  rcases N with _ | k
  · simp only [M, coeff_mk, map_sub, coeff_zero_X_mul, sub_zero]
    have h := Aint_pascal_zero ((0 : ℕ) - i)
    rw [show ((0 : ℕ) : ℤ) - (i + 1) = ((0 : ℕ) : ℤ) - i - 1 by ring, h]
  · simp only [M, coeff_mk, map_sub, coeff_succ_X_mul]
    have h := Aint_pascal ((k + 1 : ℕ) - i) k
    rw [show ((k + 1 : ℕ) : ℤ) - (i + 1) = ((k + 1 : ℕ) : ℤ) - i - 1 by ring, h]
    congr 2
    push_cast; ring

/-- `w = x C(x)`. -/
def w : PowerSeries ℤ := X * Cat

lemma one_sub_w : 1 - w = Cinv := rfl

/-- `w (1 - w) = x`, from `C^{-1} C = 1`. -/
lemma w_mul_Cinv : w * Cinv = X := by
  rw [w, mul_assoc, mul_comm Cat, Cinv_mul_Cat, mul_one]

/-- `K_i = M_{i+1} - C^{-1} M_i`. -/
def K (i : ℤ) : PowerSeries ℤ := M (i + 1) - Cinv * M i

lemma K_rec (i : ℤ) : K i = w * K (i - 1) := by
  have h1 := M_rec i
  have h2 : (i - 1) + 1 = i := by ring
  rw [K, K, h2, h1, ← w_mul_Cinv, ← one_sub_w]
  ring

lemma K_zero_eq (j : ℕ) : K 0 = w ^ j * K (-(j : ℤ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, K_rec (-(j : ℤ)), pow_succ, mul_assoc]
    congr 3
    push_cast; ring

lemma X_pow_dvd_w_pow (j : ℕ) : (X : PowerSeries ℤ) ^ j ∣ w ^ j := by
  rw [w, mul_pow]; exact dvd_mul_right _ _

lemma eq_zero_of_forall_X_pow_dvd {P : PowerSeries ℤ} (h : ∀ j : ℕ, (X : PowerSeries ℤ) ^ j ∣ P) : P = 0 := by
  ext n
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (h (n + 1))) n (Nat.lt_succ_self n)

lemma K_zero : K 0 = 0 :=
  eq_zero_of_forall_X_pow_dvd fun j => by
    rw [K_zero_eq j]; exact dvd_mul_of_dvd_left (X_pow_dvd_w_pow j) _

lemma K_nat (i : ℕ) : K i = 0 := by
  induction i with
  | zero => exact_mod_cast K_zero
  | succ i ih =>
    rw [K_rec, show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by push_cast; ring, ih, mul_zero]

lemma M_nat (i : ℕ) : M i = Cinv ^ i * M 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := K_nat i
    rw [K, sub_eq_zero] at h
    rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring, h, ih, pow_succ]
    ring

lemma M_zero : M 0 = S0 := by
  rw [S0_eq_diag]
  ext N
  simp [M, Aint_ofNat]

/-- `if` with a true condition (local, avoiding deprecated names). -/
lemma if_pos_eq {p : Prop} [Decidable p] {a b : ℤ} (h : p) : (if p then a else b) = a := by simp [h]

/-- `if` with a false condition. -/
lemma if_neg_eq {p : Prop} [Decidable p] {a b : ℤ} (h : ¬p) : (if p then a else b) = b := by simp [h]

/-- `M_i` (for `i ≥ 0`) is the left side of `H3 i`. -/
lemma M_eq_lhs (i : ℕ) :
    M i = X ^ i * (mk fun n => A n (n + i)) + ∑ r ∈ Finset.Icc 1 i, C (Aneg r (i - r)) * X ^ (i - r) := by
  ext N
  simp only [M, coeff_mk, map_add, map_sum, coeff_C_mul_X_pow, coeff_X_pow_mul']
  by_cases hN : i ≤ N
  · simp only [hN, ↓reduceIte]
    rw [Finset.sum_eq_zero, add_zero]
    · rw [show (N : ℤ) - i = ((N - i : ℕ) : ℤ) by omega, Aint_ofNat, show N - i + i = N by omega]
    · intro r hr
      rw [Finset.mem_Icc] at hr
      exact if_neg_eq (by omega)
  · simp only [hN, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single (i - N)]
    · rw [if_pos_eq (show N = i - (i - N) by omega), show (N : ℤ) - i = Int.negSucc (i - N - 1) by
        rw [Int.negSucc_eq]; omega, Aint_negSucc, show i - N - 1 + 1 = i - N by omega,
        show i - (i - N) = N by omega]
    · intro r hr hne
      rw [Finset.mem_Icc] at hr
      exact if_neg_eq (by omega)
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h

/-- **Lemma 3 of the note**, proved: `x^i ∑_n A(n,n+i) x^n + ∑_{r=1}^{i} A(-r,i-r) x^{i-r} = C^{-i} S_0`. -/
theorem lemma3 (i : ℕ) : H3 i := by
  unfold H3
  rw [← M_eq_lhs, M_nat, M_zero]

/-- **Theorem 1 of the note (Conjecture 15 of Claesson-Franklín-Steingrímsson), unconditional.**
For every `i`: `(1-x)^i (x^i S_{-i} - C^{-i} S_0) = P_i`, i.e. `x^i S_{-i} = S_0 C^{-i} + P_i/(1-x)^i`. -/
theorem theorem1 (i : ℕ) :
    (1 - X) ^ i * (X ^ i * Sneg i - Cinv ^ i * S0) = ((P i : Polynomial ℤ) : PowerSeries ℤ) :=
  main i (lemma3 i)

end

end Mahonian
