import LeanProofs.FibonacciCycle.Transfer

/-!
# Fibonacci-weighted cycles: the trace map and the transfer-matrix form of Theorem 1.1

Lemmas 3.2, 4.2, 4.3 of `fibonacci-cycle-eigenvalues/paper/fibonacci-cycle.tex`, the transfer-matrix
core of Theorem 1.1, and Proposition 4.4.
-/

namespace FibonacciCycle

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b lam : K}

/-- The commutator `[X, Y] = X Y X⁻¹ Y⁻¹`. -/
noncomputable def comm (X Y : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K := X * Y * X⁻¹ * Y⁻¹

lemma det_s (j : ℕ) : det (Mw a b lam (s j)) = 1 := det_Mw a b lam _

/-- **Lemma 3.2, trace map.** `x_{j+3} = x_{j+2} x_{j+1} - x_j`. -/
theorem trace_map (j : ℕ) : x a b lam (j + 3) = x a b lam (j + 2) * x a b lam (j + 1) - x a b lam j := by
  simp only [x]
  rw [show j + 3 = (j + 1) + 2 by ring, Mw_s_succ_succ, trace_mul_two _ (det_s _),
    Mw_s_succ_succ a b lam j, Matrix.mul_inv_rev, ← mul_assoc, mul_inv_two (det_s _), one_mul,
    trace_inv_two (det_s _)]
  ring

lemma cancel_left {X Z : Matrix (Fin 2) (Fin 2) K} (h : det X = 1) : X * (X⁻¹ * Z) = Z := by
  rw [← mul_assoc, mul_inv_two h, one_mul]

lemma cancel_left' {X Z : Matrix (Fin 2) (Fin 2) K} (h : det X = 1) : X⁻¹ * (X * Z) = Z := by
  rw [← mul_assoc, inv_mul_two h, one_mul]

lemma det_comm {X Y : Matrix (Fin 2) (Fin 2) K} (hX : det X = 1) (hY : det Y = 1) :
    det (comm X Y) = 1 := by
  simp only [comm, det_mul, det_inv_two hX, det_inv_two hY, hX, hY, mul_one]

/-- `[YX, X] = [Y, X]`. -/
lemma comm_mul_left {X Y : Matrix (Fin 2) (Fin 2) K} (hX : det X = 1) :
    comm (Y * X) X = comm Y X := by
  simp only [comm, Matrix.mul_inv_rev, mul_assoc, cancel_left hX]

/-- `tr [Y, X] = tr [X, Y]` (the two are mutually inverse). -/
lemma trace_comm_swap {X Y : Matrix (Fin 2) (Fin 2) K} (hX : det X = 1) (hY : det Y = 1) :
    trace (comm Y X) = trace (comm X Y) := by
  have h : comm Y X = (comm X Y)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    simp only [comm, mul_assoc, cancel_left hX, cancel_left hY, cancel_left' hX, cancel_left' hY,
      mul_inv_two hX, mul_inv_two hY]
  rw [h, trace_inv_two (det_comm hX hY)]

/-- **Lemma 3.2, invariant.** `tr[M_{s_{j+1}}, M_{s_j}] = tr[M_A, M_B]`. -/
theorem comm_invariant (j : ℕ) :
    trace (comm (Mw a b lam (s (j + 1))) (Mw a b lam (s j))) =
      trace (comm (Mw a b lam (s 1)) (Mw a b lam (s 0))) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, show j + 1 + 1 = j + 2 by ring, Mw_s_succ_succ, comm_mul_left (det_s _),
      trace_comm_swap (det_s _) (det_s _)]

lemma T_eq (w : K) : T w lam = !![1 - lam / w, 1 / w; -lam, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [T, E, Sm] <;> ring

lemma T_inv (w : K) : (T w lam)⁻¹ = !![1, -(1 / w); lam, 1 - lam / w] := by
  apply Matrix.inv_eq_right_inv
  rw [T_eq, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

lemma det_T' (w : K) : det (T w lam) = 1 := det_T lam w

/-- **Lemma 3.2, the invariant's value.** `tr[M_A, M_B] - 2 = λ²(a-b)²/(a²b²)`. -/
theorem comm_value (ha : a ≠ 0) (hb : b ≠ 0) :
    trace (comm (Mw a b lam (s 1)) (Mw a b lam (s 0))) - 2 =
      lam ^ 2 * (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
  have hA : Mw a b lam (s 1) = T a lam := by simp [s, Mw, wt]
  have hB : Mw a b lam (s 0) = T b lam := by simp [s, Mw, wt]
  rw [hA, hB, comm, T_inv, T_inv, T_eq, T_eq]
  simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  field_simp
  ring

/-- The initial traces `x_0 = 2 - λ/b`, `x_1 = 2 - λ/a`, `x_2 = (λ² - 2(a+b)λ + 2ab)/(ab)`. -/
lemma x_zero : x a b lam 0 = 2 - lam / b := by
  simp [x, s, Mw, wt, T, E, Sm, trace, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma x_one : x a b lam 1 = 2 - lam / a := by
  simp [x, s, Mw, wt, T, E, Sm, trace, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma x_two (ha : a ≠ 0) (hb : b ≠ 0) :
    x a b lam 2 = (lam ^ 2 - 2 * (a + b) * lam + 2 * a * b) / (a * b) := by
  simp [x, s, Mw, wt, T, E, Sm, trace, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

lemma s_ne_nil (j : ℕ) : s j ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length_s]; exact Nat.fib_pos.2 (by omega))

/-- At `λ = 0` every transfer matrix is `[[1, Σ 1/w], [0, 1]]`. -/
lemma Mw_zero (u : List Bool) :
    Mw a b 0 u = !![1, (u.map fun l => 1 / wt a b l).sum; 0, 1] := by
  induction u with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [Mw]
  | cons l u ih =>
    rw [Mw, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, E, Sm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Lemma 4.2.** For `j ≥ 2`, `M_{s_j}(λ) ≠ ±I` (weights `a ≠ b`, both positive). -/
theorem not_pm_one (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (j : ℕ) (hj : 2 ≤ j) :
    Mw a b lam (s j) ≠ 1 ∧ Mw a b lam (s j) ≠ -1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  -- if `M_{s_{i+2}} = M_{s_i} M_{s_{i+1}} = ε` then the commutator is `I`, so `λ = 0`
  have key : ∀ ε : Matrix (Fin 2) (Fin 2) K, (ε = 1 ∨ ε = -1) →
      Mw a b lam (s (i + 2)) = ε → False := by
    intro ε hε h
    set Z := Mw a b lam (s i)
    set Y := Mw a b lam (s (i + 1))
    have hZ : det Z = 1 := det_s _
    have hY : det Y = 1 := det_s _
    have hZY : Z * Y = ε := by rw [← Mw_s_succ_succ]; exact h
    have hYZ : Y * Z = ε := by
      have : Y * Z = Z⁻¹ * (Z * Y) * Z := by
        rw [← mul_assoc Z⁻¹ Z Y, inv_mul_two hZ, one_mul]
      rw [this, hZY]
      rcases hε with rfl | rfl
      · rw [mul_one, inv_mul_two hZ]
      · rw [mul_neg_one, neg_mul, inv_mul_two hZ]
    have hcomm : comm Y Z = 1 := by
      have : comm Y Z = (Y * Z) * (Z * Y)⁻¹ := by
        rw [comm, Matrix.mul_inv_rev, mul_assoc (Y * Z)]
      rw [this, hYZ, hZY]
      have hn : (-1 : Matrix (Fin 2) (Fin 2) K)⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp)
      rcases hε with rfl | rfl
      · simp
      · simp [hn]
    have hinv := comm_invariant (a := a) (b := b) (lam := lam) i
    rw [hcomm, trace_one] at hinv
    have hval := comm_value (lam := lam) ha.ne' hb.ne'
    rw [← hinv] at hval
    simp only [Fintype.card_fin, Nat.cast_ofNat, sub_self] at hval
    have hab' : (a - b) ≠ 0 := sub_ne_zero.2 hab
    have hl : lam = 0 := by
      have : lam ^ 2 * (a - b) ^ 2 = 0 := by
        rw [eq_comm, div_eq_zero_iff] at hval
        rcases hval with h | h
        · exact h
        · exact absurd h (by positivity)
      rcases mul_eq_zero.1 this with h | h
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hab'
    -- at `λ = 0` the corner entry is a positive sum
    subst hl
    have hpos : 0 < ((s (i + 2)).map fun l => 1 / wt a b l).sum := by
      apply List.sum_pos
      · intro y hy
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
        cases l <;> simp [wt, ha, hb]
      · simpa using s_ne_nil (i + 2)
    simp only [one_div] at hpos
    have h01 := congrFun (congrFun h 0) 1
    rw [Mw_zero] at h01
    rcases hε with rfl | rfl <;> simp at h01 <;> linarith
  exact ⟨fun h => key 1 (Or.inl rfl) h, fun h => key (-1) (Or.inr rfl) h⟩

/-- **Lemma 4.3.** For `j ≥ 1`, `x_{j+1}` and `x_j` do not vanish together (weights `a ≠ b`,
both nonzero). -/
theorem not_both_zero (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∀ j, 1 ≤ j → ¬ (x a b lam (j + 1) = 0 ∧ x a b lam j = 0) := by
  have h2a : x a b lam 1 = 0 → x a b lam 2 ≠ 0 := by
    intro h1 h2
    rw [x_one] at h1
    have hl : lam = 2 * a := by field_simp at h1; linarith
    rw [x_two ha hb, hl] at h2
    field_simp at h2
    exact hb (by linarith)
  have h2b : x a b lam 0 = 0 → x a b lam 2 ≠ 0 := by
    intro h0 h2
    rw [x_zero] at h0
    have hl : lam = 2 * b := by field_simp at h0; linarith
    rw [x_two ha hb, hl] at h2
    field_simp at h2
    exact ha (by linarith)
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rintro ⟨h1, h0⟩
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | hj4
    · exact h2a h0 h1
    · -- `x_3 = x_2 x_1 - x_0`
      have e : x a b lam 3 = x a b lam 2 * x a b lam 1 - x a b lam 0 := trace_map 0
      rw [h1, h0, zero_mul, zero_sub] at e
      exact h2b (by linarith) h0
    · -- `x_4 = x_3 x_2 - x_1` gives `x_1 = 0`; then `x_3 = x_2 x_1 - x_0` gives `x_0 = 0`
      have e4 : x a b lam 4 = x a b lam 3 * x a b lam 2 - x a b lam 1 := trace_map 1
      have e3 : x a b lam 3 = x a b lam 2 * x a b lam 1 - x a b lam 0 := trace_map 0
      have hx1 : x a b lam 1 = 0 := by rw [h1, h0, zero_mul, zero_sub] at e4; linarith
      have hx0 : x a b lam 0 = 0 := by rw [h0, hx1, mul_zero, zero_sub] at e3; linarith
      rw [x_one] at hx1
      rw [x_zero] at hx0
      field_simp at hx1 hx0
      exact hab (by linarith)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
      have e1 : x a b lam (i + 5) = x a b lam (i + 4) * x a b lam (i + 3) - x a b lam (i + 2) :=
        trace_map (i + 2)
      have e0 : x a b lam (i + 4) = x a b lam (i + 3) * x a b lam (i + 2) - x a b lam (i + 1) :=
        trace_map (i + 1)
      have h1' : x a b lam (i + 5) = 0 := h1
      have hx2 : x a b lam (i + 2) = 0 := by rw [h1', h0, zero_mul, zero_sub] at e1; linarith
      have hx1 : x a b lam (i + 1) = 0 := by rw [h0, hx2, mul_zero, zero_sub] at e0; linarith
      exact ih (i + 1) (by omega) (by omega) ⟨hx2, hx1⟩

/-- **Theorem 1.1, transfer-matrix form.** For `k ≥ 4` and weights `a ≠ b > 0`:
`M^{(4F_k)}(λ) = I` iff `tr M_U(λ) = 0`, `U = s_{k-1}` (the first `F_k` letters). With Lemma 2.1
(`λ` is a double eigenvalue of `L_n` iff `M^{(n)}(λ) = I`) this says the double eigenvalues of the
`4F_k`-cycle are exactly the roots of `tr M_U`. -/
theorem double_iff (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (k : ℕ) (hk : 4 ≤ k) :
    Mn a b lam (4 * Nat.fib k) = 1 ↔ trace (Mw a b lam (s (k - 1))) = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 4 := ⟨k - 4, by omega⟩
  obtain ⟨hU, hpre⟩ := word_UUVV p
  have hlen : (s (p + 3)).length = Nat.fib (p + 4) := length_s _
  rw [show p + 4 - 1 = p + 3 by omega, Mn, ← hlen, hpre]
  -- `M = M_V² M_U²` with `P = M_x`, `Q = M_y`, `M_U = QP`, `M_V = PQ`
  set P := Mw a b lam (s (p + 1))
  set Q := Mw a b lam (s p ++ s (p + 1))
  have hMU : Mw a b lam (s (p + 3)) = Q * P := by rw [hU, Mw_append]
  have hMV : Mw a b lam (s p ++ s (p + 1) ++ s (p + 1)) = P * Q := by rw [Mw_append]
  simp only [Mw_append, hMU, hMV]
  have hP : det P = 1 := det_Mw _ _ _ _
  have hQ : det Q = 1 := det_Mw _ _ _ _
  have h3 := three_cases hP hQ
  simp only [mul_assoc] at h3 ⊢
  rw [h3]
  -- cases (ii) and (iii) never occur
  have hiii := not_pm_one (lam := lam) ha hb hab (p + 3) (by omega)
  rw [hMU] at hiii
  have htrQ : trace Q = x a b lam (p + 2) := by
    simp only [Q, x, Mw_append]
    rw [trace_mul_comm, ← Mw_s_succ_succ]
  have hii := not_both_zero (lam := lam) ha.ne' hb.ne' hab (p + 1) (by omega)
  constructor
  · rintro (h | ⟨hp, hq⟩ | h | h)
    · simpa [mul_assoc] using h
    · exfalso; exact hii ⟨htrQ ▸ hq, hp⟩
    · exact absurd h (by simpa [mul_assoc] using hiii.1)
    · exact absurd h (by simpa [mul_assoc] using hiii.2)
  · intro h; left; simpa [mul_assoc] using h

lemma pre_take_of_le {n m : ℕ} (h : n ≤ m) : pre n = (pre m).take n := by
  have hm : m ≤ (s (m + 1)).length := by rw [length_s]; exact fib_succ_ge m
  rw [pre_eq_take (j := m + 1) (by omega) (by omega), pre, List.take_take, min_eq_left h]

/-- **Proposition 4.4.** For `k ≥ 4` and weights `a ≠ b > 0`, `M^{(F_k)}(λ) ≠ I` and
`M^{(2F_k)}(λ) ≠ I` for every `λ`; with Lemma 2.1, `d(F_k) = d(2F_k) = 0`. -/
theorem easy (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (k : ℕ) (hk : 4 ≤ k) :
    Mn a b lam (Nat.fib k) ≠ 1 ∧ Mn a b lam (2 * Nat.fib k) ≠ 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 4 := ⟨k - 4, by omega⟩
  have hlen : (s (p + 3)).length = Nat.fib (p + 4) := length_s _
  have hiii := not_pm_one (lam := lam) ha hb hab (p + 3) (by omega)
  constructor
  · rw [Mn, ← hlen, pre_eq_take (j := p + 3) (by omega) le_rfl, List.take_length]
    exact hiii.1
  · obtain ⟨-, hpre⟩ := word_UUVV p
    have h2 : pre (2 * (s (p + 3)).length) = s (p + 3) ++ s (p + 3) := by
      rw [pre_take_of_le (by omega : 2 * (s (p + 3)).length ≤ 4 * (s (p + 3)).length), hpre]
      simp only [List.append_assoc]
      rw [← List.append_assoc (s (p + 3)) (s (p + 3))]
      rw [List.take_left' (by simp; ring)]
    rw [Mn, ← hlen, h2, Mw_append]
    intro h
    rcases sq_eq_one_two (det_Mw _ _ _ _) h with h1 | h1
    · exact hiii.1 h1
    · exact hiii.2 h1

end FibonacciCycle
