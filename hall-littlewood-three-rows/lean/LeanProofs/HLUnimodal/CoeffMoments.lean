import LeanProofs.HLUnimodal.Linear

/-!
Theorem 7.2: log-concavity of `Σ_j e_j t^{2j} (1 + t/2)^{D-2j}` at degree `r+1` in terms of three
moments of the weights `p_j = e_j [t^{r+2}] t^{2j} (1+t/2)^{D-2j}`, with `L_j = r + 2 - 2j`:
`[t^{r+1}] · a = Σ p_j 2 L_j` and `[t^r] · a (a+1) = Σ p_j 4 L_j (L_j - 1)`, `a = D - r - 1`
(equation (moments) of the paper).
-/

open Polynomial Finset

namespace HLUnimodal

/-- `1 + t/2`. -/
noncomputable def hh : ℝ[X] := 1 + C (1 / 2 : ℝ) * X

/-- `[t^k] t^{2j} (1 + t/2)^N`. -/
noncomputable def w (N j k : ℕ) : ℝ :=
  if 2 * j ≤ k then (N.choose (k - 2 * j) : ℝ) * (1 / 2) ^ (k - 2 * j) else 0

/-- `Σ_{j ≤ n} e_j t^{2j} (1 + t/2)^{2(n-j)+ε}`. -/
noncomputable def Phi (n ε : ℕ) (e : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), C (e j) * X ^ (2 * j) * hh ^ (2 * (n - j) + ε)

lemma Phi_coeff (n ε : ℕ) (e : ℕ → ℝ) (k : ℕ) :
    (Phi n ε e).coeff k = ∑ j ∈ range (n + 1), e j * w (2 * (n - j) + ε) j k := by
  simp only [Phi, finsetSum_coeff]
  apply sum_congr rfl; intro j _
  rw [mul_assoc, coeff_C_mul, hh, coeff_term, w]

/-- One step: `C(N, k) (N - k) = C(N, k+1) (k+1)`, with halves. -/
lemma wstep (N k : ℕ) (b : ℝ) (hb : (N : ℝ) - k = b) :
    (N.choose k : ℝ) * (1 / 2) ^ k * b = (N.choose (k + 1) : ℝ) * (1 / 2) ^ (k + 1) *
        (2 * ((k : ℝ) + 1)) := by
  rcases le_or_gt k N with h | h
  · have := Nat.choose_succ_right_eq N k
    have hc : ((N.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℝ) *
        ((N - k : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_sub h, hb] at hc
    rw [pow_succ]
    linear_combination (-(1 / 2 : ℝ) ^ k) * hc
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- The two per-term identities, for `j ≤ n` and `r + 2 ≤ D = 2n + ε`. -/
lemma w_moments (n ε j r : ℕ) (hj : j ≤ n) (hr : r + 2 ≤ 2 * n + ε) :
    let N := 2 * (n - j) + ε
    let a : ℝ := (2 * n + ε : ℕ) - (r : ℝ) - 1
    let L : ℝ := (r : ℝ) + 2 - 2 * j
    w N j (r + 1) * a = w N j (r + 2) * (2 * L) ∧
    w N j r * (a * (a + 1)) = w N j (r + 2) * (4 * L * (L - 1)) := by
  intro N a L
  have hND : N + 2 * j = 2 * n + ε := by omega
  rcases le_or_gt (2 * j) r with h | h
  · obtain ⟨t, rfl⟩ : ∃ t, r = 2 * j + t := ⟨r - 2 * j, by omega⟩
    have e0 : w N j (2 * j + t) = (N.choose t : ℝ) * (1 / 2) ^ t := by
      simp [w, show 2 * j + t - 2 * j = t by omega]
    have e1 : w N j (2 * j + t + 1) = (N.choose (t + 1) : ℝ) * (1 / 2) ^ (t + 1) := by
      simp [w, show 2 * j + t + 1 - 2 * j = t + 1 by omega, show 2 * j ≤ 2 * j + t + 1 by omega]
    have e2 : w N j (2 * j + t + 2) = (N.choose (t + 2) : ℝ) * (1 / 2) ^ (t + 2) := by
      simp [w, show 2 * j + t + 2 - 2 * j = t + 2 by omega, show 2 * j ≤ 2 * j + t + 2 by omega]
    have hL : L = (t : ℝ) + 2 := by simp only [L]; push_cast; ring
    have ha : (N : ℝ) - (t + 1 : ℕ) = a := by
      simp only [a]
      have : ((2 * n + ε : ℕ) : ℝ) = (N : ℝ) + 2 * j := by exact_mod_cast hND.symm
      rw [this]; push_cast; ring
    have ha1 : (N : ℝ) - t = a + 1 := by
      simp only [a]
      have : ((2 * n + ε : ℕ) : ℝ) = (N : ℝ) + 2 * j := by exact_mod_cast hND.symm
      rw [this]; push_cast; ring
    have s1 := wstep N (t + 1) a ha
    have s0 := wstep N t (a + 1) ha1
    rw [e0, e1, e2, hL]
    push_cast at s1 s0
    constructor
    · rw [s1]; ring
    · calc (N.choose t : ℝ) * (1 / 2) ^ t * (a * (a + 1))
            = ((N.choose t : ℝ) * (1 / 2) ^ t * (a + 1)) * a := by ring
          _ = (N.choose (t + 1) : ℝ) * (1 / 2) ^ (t + 1) * a *
              (2 * ((t : ℝ) + 1)) := by rw [s0]; ring
          _ = _ := by rw [s1]; ring
  · have e0 : w N j r = 0 := by simp [w]; omega
    rcases Nat.lt_or_ge (r + 1) (2 * j) with h1 | h1
    · -- 2j ≥ r + 2
      have e1 : w N j (r + 1) = 0 := by simp [w]; omega
      rcases Nat.lt_or_ge (r + 2) (2 * j) with h2 | h2
      · have e2 : w N j (r + 2) = 0 := by simp [w]; omega
        simp [e0, e1, e2]
      · have hL : L = 0 := by
          simp only [L]
          have : (2 * j : ℕ) = r + 2 := by omega
          have : (2 : ℝ) * j = r + 2 := by exact_mod_cast this
          linarith
        simp [e0, e1, hL]
    · -- 2j = r + 1
      have hr1 : 2 * j = r + 1 := by omega
      have e1 : w N j (r + 1) = 1 := by simp [w, hr1]
      have e2 : w N j (r + 2) = (N : ℝ) * (1 / 2) := by
        simp [w, show 2 * j ≤ r + 2 by omega, show r + 2 - 2 * j = 1 by omega]
      have hL : L = 1 := by
        simp only [L]
        have : (2 : ℝ) * j = r + 1 := by exact_mod_cast hr1
        linarith
      have haN : a = N := by
        simp only [a]
        have : ((2 * n + ε : ℕ) : ℝ) = (N : ℝ) + 2 * j := by exact_mod_cast hND.symm
        rw [this]
        have : (2 : ℝ) * j = r + 1 := by exact_mod_cast hr1
        linarith
      rw [e0, e1, e2, hL, haN]
      constructor <;> ring

/-- Log-concavity of `Phi` at degree `r+1` as an inequality between three moments. -/
theorem Phi_lc_iff (n ε r : ℕ) (e : ℕ → ℝ) (hr : r + 2 ≤ 2 * n + ε) :
    let a : ℝ := (2 * n + ε : ℕ) - (r : ℝ) - 1
    let p : ℕ → ℝ := fun j ↦ e j * w (2 * (n - j) + ε) j (r + 2)
    let L : ℕ → ℝ := fun j ↦ (r : ℝ) + 2 - 2 * j
    ((Phi n ε e).coeff r * (Phi n ε e).coeff (r + 2) ≤ (Phi n ε e).coeff (r + 1) ^ 2 ↔
      a * (∑ j ∈ range (n + 1), p j) * (∑ j ∈ range (n + 1), p j * (L j * (L j - 1)))
        ≤ (a + 1) * (∑ j ∈ range (n + 1), p j * L j) ^ 2) := by
  intro a p L
  have ha : 1 ≤ a := by
    simp only [a]
    have : ((r + 2 : ℕ) : ℝ) ≤ ((2 * n + ε : ℕ) : ℝ) := by exact_mod_cast hr
    push_cast at this ⊢; linarith
  have c2 : (Phi n ε e).coeff (r + 2) = ∑ j ∈ range (n + 1), p j := Phi_coeff n ε e (r + 2)
  have c1 : (Phi n ε e).coeff (r + 1) * a = 2 * ∑ j ∈ range (n + 1), p j * L j := by
    rw [Phi_coeff, sum_mul, mul_sum]
    apply sum_congr rfl; intro j hj
    have := (w_moments n ε j r (by simp at hj; omega) hr).1
    simp only [p, L]
    rw [mul_assoc, this]; ring
  have c0 : (Phi n ε e).coeff r * (a * (a + 1)) = 4 * ∑ j ∈ range (n + 1), p j *
      (L j * (L j - 1)) := by
    rw [Phi_coeff, sum_mul, mul_sum]
    apply sum_congr rfl; intro j hj
    have := (w_moments n ε j r (by simp at hj; omega) hr).2
    simp only [p, L]
    rw [mul_assoc, this]; ring
  set g0 := (Phi n ε e).coeff r
  set g1 := (Phi n ε e).coeff (r + 1)
  set g2 := (Phi n ε e).coeff (r + 2)
  set P := ∑ j ∈ range (n + 1), p j
  set M1 := ∑ j ∈ range (n + 1), p j * L j
  set M2 := ∑ j ∈ range (n + 1), p j * (L j * (L j - 1))
  have hk : 0 < 4 * a ^ 2 * (a + 1) := by positivity
  have e1 : (g0 * g2) * (4 * a ^ 2 * (a + 1)) = 4 * (4 * (a * P * M2)) := by
    rw [c2]
    have : g0 * P * (4 * a ^ 2 * (a + 1)) = 4 * a * P * (g0 * (a * (a + 1))) := by ring
    rw [this, c0]; ring
  have e2 : g1 ^ 2 * (4 * a ^ 2 * (a + 1)) = 4 * (4 * ((a + 1) * M1 ^ 2)) := by
    have : g1 ^ 2 * (4 * a ^ 2 * (a + 1)) = 4 * (a + 1) * (g1 * a) ^ 2 := by ring
    rw [this, c1]; ring
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h hk.le
    rw [e1, e2] at this; linarith
  · intro h
    have : (g0 * g2) * (4 * a ^ 2 * (a + 1)) ≤ g1 ^ 2 * (4 * a ^ 2 * (a + 1)) := by
      rw [e1, e2]; linarith
    exact le_of_mul_le_mul_right this hk

end HLUnimodal
