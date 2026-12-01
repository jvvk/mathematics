import LeanProofs.FibonacciCycle.Main

/-!
# Fibonacci-weighted cycles: the 2-adic escape at `λ = 1` (Theorem 1.2, infinite part)

Section 5 of `fibonacci-cycle-eigenvalues/paper/fibonacci-cycle.tex`, weights `a = 1`, `b = 2`,
`λ = 1`, over `ℚ`. Instead of the 2-adic max norm `2^{ℓ(X)}` we use "`2^e X` has integer entries"
(`IntAt e X`; for a matrix with entries in `ℤ[1/2]`, as all matrices here are, this says `ℓ(X) ≤ e`), and
"`2^F y` is an odd integer" (`OddDen F y`; for `y ∈ ℤ[1/2]` this says `v₂(y) = -F`).
-/

namespace FibonacciCycle

open Matrix

/-- `P_j = M_{s_j}(1)` for weights `1, 2`. -/
abbrev P (j : ℕ) : Matrix (Fin 2) (Fin 2) ℚ := Mw (1 : ℚ) 2 1 (s j)

/-- `2^e X` has integer entries (for entries in `ℤ[1/2]`: `ℓ(X) ≤ e`). -/
def IntAt (e : ℕ) (X : Matrix (Fin 2) (Fin 2) ℚ) : Prop := ∀ i j, ∃ z : ℤ, (2 : ℚ) ^ e * X i j = z

/-- `2^F y` is an odd integer (for `y ∈ ℤ[1/2]`: `v₂(y) = -F`). -/
def OddDen (F : ℕ) (y : ℚ) : Prop := ∃ o : ℤ, Odd o ∧ (2 : ℚ) ^ F * y = o

lemma IntAt.mono {e f : ℕ} {X : Matrix (Fin 2) (Fin 2) ℚ} (h : IntAt e X) (hef : e ≤ f) :
    IntAt f X := by
  intro i j
  obtain ⟨z, hz⟩ := h i j
  refine ⟨2 ^ (f - e) * z, ?_⟩
  push_cast
  rw [← hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hef]

lemma IntAt.mul {e f : ℕ} {X Y : Matrix (Fin 2) (Fin 2) ℚ} (hX : IntAt e X) (hY : IntAt f Y) :
    IntAt (e + f) (X * Y) := by
  intro i j
  obtain ⟨z0, h0⟩ := hX i 0
  obtain ⟨z1, h1⟩ := hX i 1
  obtain ⟨w0, g0⟩ := hY 0 j
  obtain ⟨w1, g1⟩ := hY 1 j
  refine ⟨z0 * w0 + z1 * w1, ?_⟩
  rw [Matrix.mul_apply, Fin.sum_univ_two, pow_add]
  push_cast
  rw [← h0, ← h1, ← g0, ← g1]
  ring

lemma IntAt.one : IntAt 0 (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro i j
  refine ⟨if i = j then 1 else 0, ?_⟩
  fin_cases i <;> fin_cases j <;> simp

lemma IntAt.inv {e : ℕ} {X : Matrix (Fin 2) (Fin 2) ℚ} (hd : det X = 1) (h : IntAt e X) :
    IntAt e X⁻¹ := by
  rw [inv_two hd]
  intro i j
  obtain ⟨z00, h00⟩ := h 0 0
  obtain ⟨z01, h01⟩ := h 0 1
  obtain ⟨z10, h10⟩ := h 1 0
  obtain ⟨z11, h11⟩ := h 1 1
  fin_cases i <;> fin_cases j
  · exact ⟨z11, by simp [trace_fin_two]; rw [← h11]⟩
  · exact ⟨-z01, by simp; rw [← h01]⟩
  · exact ⟨-z10, by simp; rw [← h10]⟩
  · exact ⟨z00, by simp [trace_fin_two]; rw [← h00]⟩

/-- An odd `2`-adic denominator `2^F` in the trace forces `ℓ(X) ≥ F`. -/
lemma le_of_IntAt_OddDen {e F : ℕ} {X : Matrix (Fin 2) (Fin 2) ℚ} (h : IntAt e X)
    (ho : OddDen F (trace X)) : F ≤ e := by
  by_contra hlt
  push Not at hlt
  obtain ⟨o, hodd, hoe⟩ := ho
  obtain ⟨z0, h0⟩ := h 0 0
  obtain ⟨z1, h1⟩ := h 1 1
  have : (o : ℚ) = 2 ^ (F - e) * ((z0 + z1 : ℤ) : ℚ) := by
    rw [← hoe, trace_fin_two]
    push_cast
    rw [← h0, ← h1, ← mul_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
  have hz : o = 2 ^ (F - e) * (z0 + z1) := by exact_mod_cast this
  have : Even o := by
    rw [hz]
    obtain ⟨k, hk⟩ : ∃ k, F - e = k + 1 := ⟨F - e - 1, by omega⟩
    rw [hk, pow_succ]
    exact ⟨2 ^ k * (z0 + z1), by ring⟩
  exact (Int.not_even_iff_odd.2 hodd) this

/-! ### The matrices `P_0, ..., P_10` -/

lemma P_succ_succ (j : ℕ) : P (j + 2) = P j * P (j + 1) := Mw_s_succ_succ _ _ _ j

lemma P0 : P 0 = !![1 / 2, 1 / 2; -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, s, Mw, wt, T, E, Sm] <;> norm_num
lemma P1 : P 1 = !![0, 1; -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, s, Mw, wt, T, E, Sm]

lemma P2 : P 2 = !![-1 / 2, 1; -1, 0] := by
  rw [P_succ_succ, P0, P1, Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
lemma P3 : P 3 = !![-1, 0; -1 / 2, -1] := by
  rw [P_succ_succ, P1, P2, Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
lemma P4 : P 4 = !![0, -1; 1, 0] := by
  rw [P_succ_succ, P2, P3, Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
lemma P5 : P 5 = !![0, 1; -1, 1 / 2] := by
  rw [P_succ_succ, P3, P4, Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
lemma P6 : P 6 = !![1, -1 / 2; 0, 1] := by
  rw [P_succ_succ, P4, P5, Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
lemma P7 : P 7 = !![0, 1; -1, 1] := by
  rw [P_succ_succ, P5, P6, Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
lemma P8 : P 8 = !![1 / 2, 1 / 2; -1, 1] := by
  rw [P_succ_succ, P6, P7, Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
lemma P9 : P 9 = !![-1, 1; -3 / 2, 1 / 2] := by
  rw [P_succ_succ, P7, P8, Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
lemma P10 : P 10 = !![-5 / 4, 3 / 4; -1 / 2, -1 / 2] := by
  rw [P_succ_succ, P8, P9, Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- The traces `x_8, x_9, x_10 = 3/2, -1/2, -7/4` (Lemma 5.1's table). -/
lemma x8 : x (1 : ℚ) 2 1 8 = 3 / 2 := by
  rw [x, show Mw (1 : ℚ) 2 1 (s 8) = P 8 from rfl, P8, trace_fin_two_of]; norm_num
lemma x9 : x (1 : ℚ) 2 1 9 = -1 / 2 := by
  rw [x, show Mw (1 : ℚ) 2 1 (s 9) = P 9 from rfl, P9, trace_fin_two_of]; norm_num
lemma x10 : x (1 : ℚ) 2 1 10 = -7 / 4 := by
  rw [x, show Mw (1 : ℚ) 2 1 (s 10) = P 10 from rfl, P10, trace_fin_two_of]; norm_num

/-! ### Lemma 5.1: the escape -/

/-- The bound `ℓ_j ≤ ell j`: `F_{j-7}` for `j ≥ 7`, and `1` below. -/
def ell (j : ℕ) : ℕ := if 7 ≤ j then Nat.fib (j - 7) else 1

lemma intAt_mk {e : ℕ} {p q r t : ℚ} (hp : ∃ z : ℤ, (2 : ℚ) ^ e * p = z)
    (hq : ∃ z : ℤ, (2 : ℚ) ^ e * q = z) (hr : ∃ z : ℤ, (2 : ℚ) ^ e * r = z)
    (ht : ∃ z : ℤ, (2 : ℚ) ^ e * t = z) : IntAt e !![p, q; r, t] := by
  intro i j; fin_cases i <;> fin_cases j <;> simpa

/-- **Lemma 5.1, norms.** `ℓ_j ≤ F_{j-7}` for `j ≥ 7`, and `ℓ_j ≤ 1` for `j ≤ 8`. -/
theorem intAt_P : ∀ j, IntAt (ell j) (P j)
  | 0 => by rw [P0]; exact intAt_mk ⟨1, by norm_num [ell]⟩ ⟨1, by norm_num [ell]⟩ ⟨-2, by norm_num [ell]⟩ ⟨2, by norm_num [ell]⟩
  | 1 => by rw [P1]; exact intAt_mk ⟨0, by norm_num [ell]⟩ ⟨2, by norm_num [ell]⟩ ⟨-2, by norm_num [ell]⟩ ⟨2, by norm_num [ell]⟩
  | 2 => by rw [P2]; exact intAt_mk ⟨-1, by norm_num [ell]⟩ ⟨2, by norm_num [ell]⟩ ⟨-2, by norm_num [ell]⟩ ⟨0, by norm_num [ell]⟩
  | 3 => by rw [P3]; exact intAt_mk ⟨-2, by norm_num [ell]⟩ ⟨0, by norm_num [ell]⟩ ⟨-1, by norm_num [ell]⟩ ⟨-2, by norm_num [ell]⟩
  | 4 => by rw [P4]; exact intAt_mk ⟨0, by norm_num [ell]⟩ ⟨-2, by norm_num [ell]⟩ ⟨2, by norm_num [ell]⟩ ⟨0, by norm_num [ell]⟩
  | 5 => by rw [P5]; exact intAt_mk ⟨0, by norm_num [ell]⟩ ⟨2, by norm_num [ell]⟩ ⟨-2, by norm_num [ell]⟩ ⟨1, by norm_num [ell]⟩
  | 6 => by rw [P6]; exact intAt_mk ⟨2, by norm_num [ell]⟩ ⟨-1, by norm_num [ell]⟩ ⟨0, by norm_num [ell]⟩ ⟨2, by norm_num [ell]⟩
  | 7 => by rw [P7]; exact intAt_mk ⟨0, by norm_num [ell]⟩ ⟨1, by norm_num [ell]⟩ ⟨-1, by norm_num [ell]⟩ ⟨1, by norm_num [ell]⟩
  | 8 => by rw [P8]; exact intAt_mk ⟨1, by norm_num [ell]⟩ ⟨1, by norm_num [ell]⟩ ⟨-2, by norm_num [ell]⟩ ⟨2, by norm_num [ell]⟩
  | j + 9 => by
    have h := (intAt_P (j + 7)).mul (intAt_P (j + 8))
    rw [← P_succ_succ (j + 7)] at h
    have : ell (j + 7) + ell (j + 8) = ell (j + 9) := by
      simp only [ell, show 7 ≤ j + 7 by omega, show 7 ≤ j + 8 by omega, show 7 ≤ j + 9 by omega,
        ite_true, show j + 7 - 7 = j by omega, show j + 8 - 7 = j + 1 by omega,
        show j + 9 - 7 = j + 2 by omega, Nat.fib_add_two]
    rwa [this] at h

lemma OddDen.comb {F1 F2 F3 : ℕ} {y1 y2 y3 : ℚ} (h1 : OddDen F1 y1) (h2 : OddDen F2 y2)
    (h3 : OddDen F3 y3) (hlt : F3 < F1 + F2) : OddDen (F1 + F2) (y1 * y2 - y3) := by
  obtain ⟨o1, ho1, e1⟩ := h1
  obtain ⟨o2, ho2, e2⟩ := h2
  obtain ⟨o3, -, e3⟩ := h3
  obtain ⟨k, hk⟩ : ∃ k, F1 + F2 - F3 = k + 1 := ⟨F1 + F2 - F3 - 1, by omega⟩
  refine ⟨o1 * o2 - 2 ^ (k + 1) * o3, ?_, ?_⟩
  · rw [pow_succ]
    exact (ho1.mul ho2).sub_even ⟨2 ^ k * o3, by ring⟩
  · have hpow : (2 : ℚ) ^ (F1 + F2) = 2 ^ (k + 1) * 2 ^ F3 := by
      rw [← pow_add, show k + 1 + F3 = F1 + F2 by omega]
    calc (2 : ℚ) ^ (F1 + F2) * (y1 * y2 - y3)
        = (2 ^ F1 * y1) * (2 ^ F2 * y2) - 2 ^ (k + 1) * (2 ^ F3 * y3) := by
          rw [mul_sub]
          congr 1
          · rw [pow_add]; ring
          · rw [hpow]; ring
      _ = _ := by rw [e1, e2, e3]; push_cast; ring

/-- **Lemma 5.1, traces.** `v₂(x_j(1)) = -F_{j-7}` for `j ≥ 8` (the paper states `j ≥ 9`). -/
theorem trace_odd : ∀ j, 8 ≤ j → OddDen (Nat.fib (j - 7)) (x (1 : ℚ) 2 1 j)
  | 8, _ => ⟨3, by decide, by rw [x8]; norm_num⟩
  | 9, _ => ⟨-1, by decide, by rw [x9]; norm_num⟩
  | 10, _ => ⟨-7, by decide, by rw [x10]; norm_num [Nat.fib]⟩
  | j + 11, _ => by
    have e : x (1 : ℚ) 2 1 (j + 11) =
        x (1 : ℚ) 2 1 (j + 10) * x (1 : ℚ) 2 1 (j + 9) - x (1 : ℚ) 2 1 (j + 8) := trace_map (j + 8)
    rw [e]
    have h := OddDen.comb (trace_odd (j + 10) (by omega)) (trace_odd (j + 9) (by omega))
      (trace_odd (j + 8) (by omega)) (by
        simp only [show j + 10 - 7 = j + 3 by omega, show j + 9 - 7 = j + 2 by omega,
          show j + 8 - 7 = j + 1 by omega]
        have := Nat.fib_pos.2 (show 0 < j + 3 by omega)
        have := Nat.fib_mono (show j + 1 ≤ j + 2 by omega)
        omega)
    have hf : Nat.fib (j + 10 - 7) + Nat.fib (j + 9 - 7) = Nat.fib (j + 11 - 7) := by
      simp only [show j + 10 - 7 = j + 3 by omega, show j + 9 - 7 = j + 2 by omega,
        show j + 11 - 7 = j + 2 + 2 by omega, Nat.fib_add_two]
      ring
    rwa [hf] at h

/-- **Lemma 5.1, exact norms.** For `j ≥ 9`, `ℓ_j ≥ F_{j-7}`: no smaller power of `2` clears the
denominators of `P_j`. -/
theorem fib_le_of_intAt {j e : ℕ} (hj : 9 ≤ j) (h : IntAt e (P j)) : Nat.fib (j - 7) ≤ e :=
  le_of_IntAt_OddDen h (trace_odd j (by omega))

/-! ### Lemma 5.2: the Zeckendorf factorisation -/

/-- **Lemma 5.2, one step.** The first `n` letters are `s_j` (with `F_{j+1}` the greatest Fibonacci
number `≤ n`) followed by the first `n - F_{j+1}` letters. -/
theorem pre_zeck {n : ℕ} (hn : 0 < n) :
    pre n = s (Nat.greatestFib n - 1) ++ pre (n - Nat.fib (Nat.greatestFib n)) := by
  set g := Nat.greatestFib n
  have hg2 : 2 ≤ g := Nat.le_greatestFib.2 (by simp; omega)
  obtain ⟨j, hj⟩ : ∃ j, g = j + 2 := ⟨g - 2, by omega⟩
  have hle : Nat.fib g ≤ n := Nat.fib_greatestFib_le n
  have hlt : n < Nat.fib (g + 1) := Nat.lt_fib_greatestFib_add_one n
  rw [hj] at hle hlt ⊢
  rw [show j + 2 - 1 = j + 1 by omega]
  have hs : s (j + 2) = s (j + 1) ++ s j := rfl
  rw [pre_eq_take (j := j + 2) (by omega) (by rw [length_s]; omega), hs, List.take_append,
    List.take_of_length_le (by rw [length_s]; omega), length_s]
  congr 1
  rcases j with _ | j
  · -- `s_0`: the remainder is empty
    have : n - Nat.fib (0 + 2) = 0 := by
      have : Nat.fib (0 + 2 + 1) = 2 := by decide
      have : Nat.fib (0 + 2) = 1 := by decide
      omega
    rw [show 0 + 1 = 1 by rfl, this]
    simp [pre]
  · have hle' : Nat.fib (j + 3) ≤ n := hle
    have hlt' : n < Nat.fib (j + 4) := hlt
    have A : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
    rw [pre_eq_take (j := j + 1) (by omega) (by
      rw [length_s]
      show n - Nat.fib (j + 3) ≤ Nat.fib (j + 2)
      omega)]

lemma Mn_zero : Mn (1 : ℚ) 2 1 0 = 1 := by simp [Mn, pre, Mw]

lemma mem_zeck_le : ∀ r, ∀ g ∈ Nat.zeckendorf r, g ≤ Nat.greatestFib r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro g hg
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp at hg
    · rw [Nat.zeckendorf_of_pos hr] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact le_rfl
      · have hlt : r - Nat.fib (Nat.greatestFib r) < r :=
          Nat.sub_lt hr (Nat.fib_pos.2 (Nat.greatestFib_pos.2 hr))
        have := ih _ hlt g hg
        have := Nat.greatestFib_sub_fib_greatestFib_le_greatestFib hr.ne'
        omega

/-- `ℓ(M^{(r)}(1)) ≤ Σ_{g ∈ Zeck(r)} ell(g - 1)`. -/
theorem intAt_Mn : ∀ r, IntAt (((Nat.zeckendorf r).map fun g => ell (g - 1)).sum) (Mn (1 : ℚ) 2 1 r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [Nat.zeckendorf_zero, List.map_nil, List.sum_nil, Mn_zero]; exact IntAt.one
    · rw [Nat.zeckendorf_of_pos hr, List.map_cons, List.sum_cons, Mn, pre_zeck hr, Mw_append,
        add_comm]
      have hlt : r - Nat.fib (Nat.greatestFib r) < r :=
        Nat.sub_lt hr (Nat.fib_pos.2 (Nat.greatestFib_pos.2 hr))
      exact (ih _ hlt).mul (intAt_P _)

/-! ### The sum bound -/

local instance : IsTrans ℕ fun a b ↦ b + 2 ≤ a where
  trans _a _b _c hba hcb := hcb.trans <| le_self_add.trans hba

lemma zeck_pairwise (r : ℕ) : ((Nat.zeckendorf r) ++ [0]).Pairwise (fun a b => b + 2 ≤ a) :=
  List.isChain_iff_pairwise.1 (Nat.isZeckendorfRep_zeckendorf r)

lemma two_mul_length_le : ∀ (l : List ℕ) (h : ℕ), (l ++ [0]).Pairwise (fun a b => b + 2 ≤ a) →
    (∀ g ∈ l, g ≤ h) → 2 * l.length ≤ h
  | [], _, _, _ => by simp
  | g :: l, h, hp, hl => by
    rw [List.cons_append, List.pairwise_cons] at hp
    have hg0 : 0 + 2 ≤ g := hp.1 0 (by simp)
    have := two_mul_length_le l (g - 2) hp.2 (fun b hb => by
      have := hp.1 b (by simp [hb]); omega)
    have := hl g (by simp)
    simp only [List.length_cons]
    omega

lemma ell_le_one {j : ℕ} (hj : j ≤ 8) : ell j ≤ 1 := by
  unfold ell
  split_ifs with h
  · interval_cases j <;> decide
  · exact le_rfl

lemma small_sum (l : List ℕ) (hp : (l ++ [0]).Pairwise (fun a b => b + 2 ≤ a))
    (hl : ∀ g ∈ l, g ≤ 9) : (l.map fun g => ell (g - 1)).sum ≤ 4 := by
  have h1 : (l.map fun g => ell (g - 1)).sum ≤ l.length := by
    have := List.sum_le_length_nsmul (l.map fun g => ell (g - 1)) 1 (by
      intro y hy
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
      exact ell_le_one (by have := hl g hg; omega))
    simpa using this
  have := two_mul_length_le l 9 hp hl
  omega

lemma big_sum : ∀ (l : List ℕ) (H : ℕ), (l ++ [0]).Pairwise (fun a b => b + 2 ≤ a) →
    10 ≤ H → (∀ g ∈ l, g < H) → (l.map fun g => ell (g - 1)).sum ≤ Nat.fib (H - 8) + 3
  | [], H, _, _, _ => by simp
  | g :: l, H, hp, hH, hl => by
    have hp' := hp
    rw [List.cons_append, List.pairwise_cons] at hp'
    have hgH := hl g (by simp)
    have hfib2 : 1 ≤ Nat.fib (H - 8) := Nat.fib_pos.2 (by omega)
    by_cases hg9 : g ≤ 9
    · have := small_sum (g :: l) hp (fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hg9
        · have := hp'.1 b (by simp [hb]); omega)
      omega
    · have hell : ell (g - 1) = Nat.fib (g - 8) := by
        simp only [ell, show 7 ≤ g - 1 by omega, ite_true, show g - 1 - 7 = g - 8 by omega]
      simp only [List.map_cons, List.sum_cons, hell]
      by_cases hg10 : g = 10
      · subst hg10
        have := small_sum l hp'.2 (fun b hb => by have := hp'.1 b (by simp [hb]); omega)
        have h3 : Nat.fib 3 ≤ Nat.fib (H - 8) := Nat.fib_mono (by omega)
        have : Nat.fib 2 = 1 := rfl
        have : Nat.fib 3 = 2 := rfl
        simp only [show 10 - 8 = 2 by rfl]
        omega
      · have ih := big_sum l (g - 1) hp'.2 (by omega) (fun b hb => by
          have := hp'.1 b (by simp [hb]); omega)
        have hf : Nat.fib (g - 8) + Nat.fib (g - 1 - 8) = Nat.fib (g - 7) := by
          rw [show g - 7 = (g - 9) + 2 by omega, Nat.fib_add_two, show g - 1 - 8 = g - 9 by omega,
            show g - 8 = g - 9 + 1 by omega]
          ring
        have hm : Nat.fib (g - 7) ≤ Nat.fib (H - 8) := Nat.fib_mono (by omega)
        omega

/-- **Theorem 1.2, infinite part.** For weights `1, 2`: if `1` is a double eigenvalue of the
`n`-cycle, i.e. `M^{(n)}(1) = I` (Lemma 2.1), then `n < F_15 = 610`. The remaining finite check
(for `1 ≤ n < 610`, `M^{(n)}(1) = I` exactly when `n ∈ {20, 33, 53, 106}`) is the paper's exact
computation (`verify/lam1.py`), not redone here. -/
theorem lam_one_bound {n : ℕ} (h : Mn (1 : ℚ) 2 1 n = 1) : n < 610 := by
  by_contra hge
  push Not at hge
  have hn : 0 < n := by omega
  set g := Nat.greatestFib n with hg
  have hg15 : 15 ≤ g := Nat.le_greatestFib.2 (by rw [show Nat.fib 15 = 610 by decide]; exact hge)
  set r := n - Nat.fib g
  -- `M^{(n)} = M^{(r)} P_{g-1}`, so `P_{g-1} = (M^{(r)})⁻¹`
  have hsplit : Mn (1 : ℚ) 2 1 r * P (g - 1) = 1 := by
    have := h; rw [Mn, pre_zeck hn, Mw_append] at this; exact this
  have hP : P (g - 1) = (Mn (1 : ℚ) 2 1 r)⁻¹ := (Matrix.inv_eq_right_inv hsplit).symm
  have hint : IntAt (((Nat.zeckendorf r).map fun g => ell (g - 1)).sum) (Mn (1 : ℚ) 2 1 r)⁻¹ :=
    (intAt_Mn r).inv (det_Mw _ _ _ _)
  rw [← hP] at hint
  have hlow := fib_le_of_intAt (by omega : 9 ≤ g - 1) hint
  -- the Zeckendorf indices of `r` are below `g - 1`
  have hbound := big_sum (Nat.zeckendorf r) (g - 1) (zeck_pairwise r) (by omega) (by
    intro b hb
    have h1 := mem_zeck_le r b hb
    have h2 : Nat.greatestFib r ≤ g - 2 :=
      Nat.greatestFib_sub_fib_greatestFib_le_greatestFib hn.ne'
    omega)
  have hf : Nat.fib (g - 1 - 7) = Nat.fib (g - 1 - 8) + Nat.fib (g - 10) := by
    rw [show g - 1 - 7 = (g - 10) + 2 by omega, Nat.fib_add_two, show g - 1 - 8 = g - 10 + 1 by omega]
    ring
  have h5 : Nat.fib 5 ≤ Nat.fib (g - 10) := Nat.fib_mono (by omega)
  have : Nat.fib 5 = 5 := rfl
  omega

end FibonacciCycle

#print axioms FibonacciCycle.word_UUVV
#print axioms FibonacciCycle.three_cases
#print axioms FibonacciCycle.trace_map
#print axioms FibonacciCycle.comm_invariant
#print axioms FibonacciCycle.comm_value
#print axioms FibonacciCycle.not_pm_one
#print axioms FibonacciCycle.not_both_zero
#print axioms FibonacciCycle.double_iff
#print axioms FibonacciCycle.easy
#print axioms FibonacciCycle.intAt_P
#print axioms FibonacciCycle.trace_odd
#print axioms FibonacciCycle.pre_zeck
#print axioms FibonacciCycle.lam_one_bound
