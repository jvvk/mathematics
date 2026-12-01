import Mathlib

/-!
# Fibonacci-weighted cycles: words, transfer matrices, the trace map

Sections 2-4 of `fibonacci-cycle-eigenvalues/paper/fibonacci-cycle.tex`, over any ordered field `K`
(the paper's weights `a ≠ b > 0` and real `λ`; Section 5 uses `K = ℚ`). Letters: `true = A`,
`false = B`. `Mw u = T(w(u_m)) ⋯ T(w(u_1))`, so `Mw (u ++ v) = Mw v * Mw u`.
-/

namespace FibonacciCycle

open Matrix

/-- `s 0 = B`, `s 1 = A`, `s (j+2) = s (j+1) s j`. -/
def s : ℕ → List Bool
  | 0 => [false]
  | 1 => [true]
  | j + 2 => s (j + 1) ++ s j

lemma length_s : ∀ j, (s j).length = Nat.fib (j + 1)
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [s, List.length_append, length_s (j + 1), length_s j,
      show j + 2 + 1 = (j + 1) + 2 by ring, Nat.fib_add_two (n := j + 1)]; ring

lemma s_prefix_succ (j : ℕ) (hj : 1 ≤ j) : s j <+: s (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [show i + 1 + 1 = i + 2 by ring, s]
  exact List.prefix_append _ _

lemma s_prefix {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : s i <+: s j := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j hij ih => exact ih.trans (s_prefix_succ j (by omega))

/-- The first `n` letters of the Fibonacci word `f = ABAABABAAB⋯`. -/
def pre (n : ℕ) : List Bool := (s (n + 1)).take n

lemma fib_succ_ge (n : ℕ) : n ≤ Nat.fib (n + 2) := by
  have h1 := Nat.le_fib_add_one (n + 1)
  have h2 : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_mono (by omega)
  omega

lemma pre_eq_take {n j : ℕ} (hj : 1 ≤ j) (hn : n ≤ (s j).length) : pre n = (s j).take n := by
  have hn1 : n ≤ (s (n + 1)).length := by rw [length_s]; exact fib_succ_ge n
  rcases le_total (n + 1) j with h | h
  · obtain ⟨t, ht⟩ := s_prefix (by omega : 1 ≤ n + 1) h
    rw [pre, ← ht, List.take_append_of_le_length hn1]
  · obtain ⟨t, ht⟩ := s_prefix hj h
    rw [pre, ← ht, List.take_append_of_le_length hn]

/-- **Lemma 3.1.** For `m = p + 3`, `U = s m = x y` with `x = s (m-2)`, `y = s (m-3) s (m-2)`, and
the first `4|U|` letters of `f` are `U U V V` with `V = y x`. -/
theorem word_UUVV (p : ℕ) :
    s (p + 3) = s (p + 1) ++ (s p ++ s (p + 1)) ∧
    pre (4 * (s (p + 3)).length) =
      s (p + 3) ++ s (p + 3) ++ (s p ++ s (p + 1) ++ s (p + 1)) ++
        (s p ++ s (p + 1) ++ s (p + 1)) := by
  have hU : s (p + 3) = s (p + 1) ++ (s p ++ s (p + 1)) := by simp [s]
  refine ⟨hU, ?_⟩
  set W := s (p + 3) ++ s (p + 3) ++ (s p ++ s (p + 1) ++ s (p + 1)) ++
    (s p ++ s (p + 1) ++ s (p + 1))
  have h6 : s (p + 6) = W ++ s p := by simp [W, s]
  have hW : W.length = 4 * (s (p + 3)).length := by
    simp only [W, List.length_append, hU]; ring
  rw [pre_eq_take (j := p + 6) (by omega) (by rw [h6, List.length_append]; omega), h6, ← hW,
    List.take_left]

variable {K : Type*} [Field K] [CharZero K]

/-- `E(w) = [[1, 1/w], [0, 1]]`. -/
def E (w : K) : Matrix (Fin 2) (Fin 2) K := !![1, 1 / w; 0, 1]
/-- `S = [[1, 0], [-λ, 1]]`. -/
def Sm (lam : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; -lam, 1]
/-- The transfer matrix of one edge of weight `w`. -/
def T (w lam : K) : Matrix (Fin 2) (Fin 2) K := E w * Sm lam

/-- Weight of a letter: `A ↦ a`, `B ↦ b`. -/
def wt (a b : K) : Bool → K
  | true => a
  | false => b

/-- `M_u = T(w(u_m)) ⋯ T(w(u_1))`. -/
def Mw (a b lam : K) : List Bool → Matrix (Fin 2) (Fin 2) K
  | [] => 1
  | x :: u => Mw a b lam u * T (wt a b x) lam

variable (a b lam : K)

lemma Mw_append (u v : List Bool) : Mw a b lam (u ++ v) = Mw a b lam v * Mw a b lam u := by
  induction u with
  | nil => simp [Mw]
  | cons x u ih => simp [Mw, ih, mul_assoc]

lemma det_T (w : K) : det (T w lam) = 1 := by
  simp [T, E, Sm, det_fin_two]

lemma det_Mw (u : List Bool) : det (Mw a b lam u) = 1 := by
  induction u with
  | nil => simp [Mw]
  | cons x u ih => simp [Mw, det_mul, ih, det_T]

/-- `M^{(n)}`: the transfer matrix once round the `n`-cycle. -/
def Mn (n : ℕ) : Matrix (Fin 2) (Fin 2) K := Mw a b lam (pre n)

/-- The traces `x_j = tr M_{s_j}`. -/
def x (j : ℕ) : K := trace (Mw a b lam (s j))

lemma Mw_s_succ_succ (j : ℕ) :
    Mw a b lam (s (j + 2)) = Mw a b lam (s j) * Mw a b lam (s (j + 1)) := by
  rw [s, Mw_append]

/-! ### 2×2 matrices of determinant 1 -/

variable {a b lam}

lemma sq_two (X : Matrix (Fin 2) (Fin 2) K) : X * X = trace X • X - det X • (1 : Matrix _ _ K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace, det_fin_two] <;> ring

lemma inv_two {X : Matrix (Fin 2) (Fin 2) K} (h : det X = 1) :
    X⁻¹ = trace X • (1 : Matrix _ _ K) - X := by
  apply Matrix.inv_eq_right_inv
  rw [mul_sub, Matrix.mul_smul, mul_one, sq_two, h, one_smul]
  abel

lemma mul_inv_two {X : Matrix (Fin 2) (Fin 2) K} (h : det X = 1) : X * X⁻¹ = 1 :=
  Matrix.mul_nonsing_inv X (by rw [h]; exact isUnit_one)

lemma inv_mul_two {X : Matrix (Fin 2) (Fin 2) K} (h : det X = 1) : X⁻¹ * X = 1 :=
  Matrix.nonsing_inv_mul X (by rw [h]; exact isUnit_one)

lemma trace_inv_two {X : Matrix (Fin 2) (Fin 2) K} (h : det X = 1) : trace X⁻¹ = trace X := by
  rw [inv_two h, trace_sub, trace_smul, trace_one]
  simp; ring

lemma det_inv_two {X : Matrix (Fin 2) (Fin 2) K} (h : det X = 1) : det X⁻¹ = 1 := by
  rw [det_nonsing_inv, h, Ring.inverse_one]

/-- `tr(XY) = tr X tr Y - tr(X Y⁻¹)` for `det Y = 1`. -/
lemma trace_mul_two (X : Matrix (Fin 2) (Fin 2) K) {Y : Matrix (Fin 2) (Fin 2) K}
    (h : det Y = 1) : trace (X * Y) = trace X * trace Y - trace (X * Y⁻¹) := by
  rw [inv_two h, mul_sub, Matrix.mul_smul, mul_one, trace_sub, trace_smul]
  simp; ring

/-- `X² = I` with `det X = 1` forces `X = ±I`. -/
lemma sq_eq_one_two {X : Matrix (Fin 2) (Fin 2) K} (h : det X = 1) (h2 : X * X = 1) :
    X = 1 ∨ X = -1 := by
  have e := sq_two X
  rw [h2, h, one_smul] at e
  have ht : trace X • X = (2 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [two_smul]; exact (eq_sub_iff_add_eq.1 e).symm
  have htr : trace X ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht
    have := congrFun (congrFun ht 0) 0
    simp at this
  have hX : X = (2 / trace X) • (1 : Matrix _ _ K) := by
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← ht, smul_smul, inv_mul_cancel₀ htr, one_smul]
  have hdet := h
  rw [hX, det_smul, det_one] at hdet
  simp only [Fintype.card_fin, mul_one] at hdet
  have : (2 / trace X - 1) * (2 / trace X + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.1 this with h1 | h1
  · left; rw [hX, sub_eq_zero.1 h1, one_smul]
  · right; rw [hX, eq_neg_of_add_eq_zero_left h1, neg_one_smul]

/-- **Lemma 4.1 (the 2×2 identity).** With `det P = det Q = 1`, `C = QP`, `D = PQ`:
`D²C² = I` iff `tr C = 0`, or `tr P = tr Q = 0`, or `C = ±I`. -/
theorem three_cases {P Q : Matrix (Fin 2) (Fin 2) K} (hP : det P = 1) (hQ : det Q = 1) :
    P * Q * (P * Q) * (Q * P * (Q * P)) = 1 ↔
      trace (Q * P) = 0 ∨ (trace P = 0 ∧ trace Q = 0) ∨ Q * P = 1 ∨ Q * P = -1 := by
  set C := Q * P with hC
  set D := P * Q with hD
  have hdC : det C = 1 := by rw [hC, det_mul, hP, hQ, one_mul]
  have hdD : det D = 1 := by rw [hD, det_mul, hP, hQ, one_mul]
  have htD : trace D = trace C := by rw [hD, hC, trace_mul_comm]
  set t := trace C with ht
  have hC2 := sq_two C
  have hD2 := sq_two D
  rw [hdC, one_smul] at hC2
  rw [hdD, one_smul, htD] at hD2
  constructor
  · intro h
    -- D² = C⁻²
    have hDD : D * D = C⁻¹ * C⁻¹ := by
      calc D * D = D * D * (C * C) * (C⁻¹ * C⁻¹) := by
            rw [mul_assoc (D * D), show C * C * (C⁻¹ * C⁻¹) = 1 by
              rw [mul_assoc, ← mul_assoc C C⁻¹, mul_inv_two hdC, one_mul, mul_inv_two hdC],
              mul_one]
        _ = C⁻¹ * C⁻¹ := by rw [h, one_mul]
    have hCi2 := sq_two C⁻¹
    rw [det_inv_two hdC, trace_inv_two hdC, one_smul] at hCi2
    rw [hD2, hCi2] at hDD
    have hsm : t • (D - C⁻¹) = 0 := by rw [smul_sub]; rw [sub_eq_zero]; exact sub_left_injective hDD
    rcases eq_or_ne t 0 with h0 | h0
    · exact Or.inl h0
    · right
      have hDC : D = C⁻¹ := by
        rw [smul_eq_zero] at hsm
        exact sub_eq_zero.1 (hsm.resolve_left h0)
      -- P Q Q P = I, so Q² = P⁻²
      have hPQQP : P * (Q * Q) * P = 1 := by
        have : D * C = 1 := by rw [hDC, inv_mul_two hdC]
        rw [hD, hC] at this
        simpa [mul_assoc] using this
      have hQQ : Q * Q = P⁻¹ * P⁻¹ := by
        calc Q * Q = P⁻¹ * (P * (Q * Q) * P) * P⁻¹ := by
              simp only [mul_assoc, mul_inv_two hP, mul_one]
              rw [← mul_assoc, inv_mul_two hP, one_mul]
          _ = P⁻¹ * P⁻¹ := by rw [hPQQP, mul_one]
      have hQ2 := sq_two Q
      have hPi2 := sq_two P⁻¹
      rw [hQ, one_smul] at hQ2
      rw [det_inv_two hP, trace_inv_two hP, one_smul] at hPi2
      rw [hQ2, hPi2] at hQQ
      have hlin : trace Q • Q = trace P • P⁻¹ := sub_left_injective hQQ
      by_cases hp : trace P = 0
      · by_cases hq : trace Q = 0
        · exact Or.inl ⟨hp, hq⟩
        · exfalso
          rw [hp, zero_smul, smul_eq_zero] at hlin
          rcases hlin with h1 | h1
          · exact hq h1
          · rw [h1, Matrix.det_zero] at hQ; exact zero_ne_one hQ
      · by_cases hq : trace Q = 0
        · exfalso
          rw [hq, zero_smul] at hlin
          have := (smul_eq_zero.1 hlin.symm).resolve_left hp
          have h1 := det_inv_two hP
          rw [this, Matrix.det_zero] at h1; exact zero_ne_one h1
        · right
          have hQe : Q = (trace P / trace Q) • P⁻¹ := by
            rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← hlin, smul_smul, inv_mul_cancel₀ hq,
              one_smul]
          have hd := hQ
          rw [hQe, det_smul, det_inv_two hP] at hd
          simp only [Fintype.card_fin, mul_one] at hd
          have : (trace P / trace Q - 1) * (trace P / trace Q + 1) = 0 := by
            linear_combination hd
          rcases mul_eq_zero.1 this with h1 | h1
          · left
            rw [hC, hQe, sub_eq_zero.1 h1, one_smul, inv_mul_two hP]
          · right
            rw [hC, hQe, eq_neg_of_add_eq_zero_left h1, neg_one_smul, neg_mul,
              inv_mul_two hP]
  · rintro (h0 | ⟨hp, hq⟩ | h1 | h1)
    · -- C² = D² = -I
      rw [← ht, h0, zero_smul, zero_sub] at hC2
      rw [h0, zero_smul, zero_sub] at hD2
      rw [hD2, hC2]; simp
    · -- P² = Q² = -I
      have hP2 := sq_two P
      have hQ2 := sq_two Q
      rw [hP, hp, zero_smul, one_smul, zero_sub] at hP2
      rw [hQ, hq, zero_smul, one_smul, zero_sub] at hQ2
      calc P * Q * (P * Q) * (Q * P * (Q * P))
          = P * Q * P * (Q * Q) * P * Q * P := by simp only [mul_assoc]
        _ = -(P * Q * (P * P) * Q * P) := by rw [hQ2]; simp [mul_assoc]
        _ = P * (Q * Q) * P := by rw [hP2]; simp [mul_assoc]
        _ = 1 := by rw [hQ2]; simp [mul_assoc, hP2]
    · -- C = I, so D = P C P⁻¹ = I
      have hDe : D = 1 := by
        have : D = P * C * P⁻¹ := by
          rw [hD, hC, ← mul_assoc P Q P, mul_assoc (P * Q) P P⁻¹, mul_inv_two hP, mul_one]
        rw [this, h1, mul_one, mul_inv_two hP]
      rw [hDe, h1]; simp
    · have hDe : D = -1 := by
        have : D = P * C * P⁻¹ := by
          rw [hD, hC, ← mul_assoc P Q P, mul_assoc (P * Q) P P⁻¹, mul_inv_two hP, mul_one]
        rw [this, h1, mul_neg_one, neg_mul, mul_inv_two hP]
      rw [hDe, h1]; simp

end FibonacciCycle
