import LeanProofs.HLUnimodal.Defs
import LeanProofs.HLUnimodal.TrinomialStep

/-!
Lemma 7.4: for `m ≥ 1` and `0 < γ ≤ (m+1)/2`, `(1 + t + γ t^2)^m` is log-concave.
This file proves the inequalities (`LCIneq`); `Report.lean` adds nonnegativity and states the result
in the paper's form.

Route (simpler than the paper's count of two-row arrays, recorded as a deviation): the coefficients
`A_r` satisfy the three-term recurrence `(r+1) A_{r+1} = (m-r) A_r + γ (2m-r+1) A_{r-1}`, from
`p · (p^m)' = m p' p^m`. For `1 ≤ r ≤ m` the ratio `x_r = A_r / A_{r-1}` lies between the positive
roots of two quadratics (`TrinomialStep`), the lower bound being log-concavity at `r`; the bound on
`γ` enters at `r = 1` and in the step. The symmetry `A_{2m-r} = γ^{m-r} A_r` gives the other half.
-/

open Polynomial

namespace HLUnimodal

/-- The trinomial `1 + t + γ t^2`. -/
noncomputable def tri (γ : ℝ) : ℝ[X] := 1 + X + C γ * X ^ 2

lemma tri_mul_coeff_add_two (γ : ℝ) (g : ℝ[X]) (n : ℕ) :
    (tri γ * g).coeff (n + 2) = g.coeff (n + 2) + g.coeff (n + 1) + γ * g.coeff n := by
  have h2 : (C γ * X ^ 2 * g).coeff (n + 2) = γ * g.coeff n := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul]
  have h1 : (X * g).coeff (n + 2) = g.coeff (n + 1) := coeff_X_mul g (n + 1)
  simp only [tri, add_mul, one_mul, coeff_add, h1, h2]

lemma tri_mul_coeff_one (γ : ℝ) (g : ℝ[X]) :
    (tri γ * g).coeff 1 = g.coeff 1 + g.coeff 0 := by
  have h2 : (C γ * X ^ 2 * g).coeff 1 = 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']; simp
  have h1 : (X * g).coeff 1 = g.coeff 0 := coeff_X_mul g 0
  simp only [tri, add_mul, one_mul, coeff_add, h1, h2, add_zero]

lemma tri_mul_coeff_zero (γ : ℝ) (g : ℝ[X]) : (tri γ * g).coeff 0 = g.coeff 0 := by
  simp [tri, add_mul, mul_assoc]

lemma derivative_tri (γ : ℝ) : derivative (tri γ) = 1 + C (2 * γ) * X := by
  simp only [tri, derivative_add, derivative_one, derivative_X, derivative_C_mul_X_pow]
  simp [map_mul, mul_comm]

lemma dtri_mul_coeff_succ (γ : ℝ) (g : ℝ[X]) (n : ℕ) :
    (derivative (tri γ) * g).coeff (n + 1) = g.coeff (n + 1) + 2 * γ * g.coeff n := by
  rw [derivative_tri, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul]

lemma dtri_mul_coeff_zero (γ : ℝ) (g : ℝ[X]) :
    (derivative (tri γ) * g).coeff 0 = g.coeff 0 := by
  rw [derivative_tri, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]; simp

/-- `p · (p^m)' = m p' p^m`. -/
lemma tri_mul_derivative_pow (γ : ℝ) (m : ℕ) :
    tri γ * derivative (tri γ ^ m) = C (m : ℝ) * (derivative (tri γ) * tri γ ^ m) := by
  rcases m with _ | k
  · simp
  · rw [derivative_pow, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring

/-- The coefficients `A_r`. -/
noncomputable def A (γ : ℝ) (m r : ℕ) : ℝ := (tri γ ^ m).coeff r

lemma A_zero (γ : ℝ) (m : ℕ) : A γ m 0 = 1 := by
  simp [A, coeff_zero_eq_eval_zero, tri]

lemma A_one (γ : ℝ) (m : ℕ) : A γ m 1 = m := by
  have h := congrArg (fun p ↦ p.coeff 0) (tri_mul_derivative_pow γ m)
  simp only [tri_mul_coeff_zero, coeff_C_mul, dtri_mul_coeff_zero, coeff_derivative] at h
  simp only [A]
  have h0 : (tri γ ^ m).coeff 0 = 1 := A_zero γ m
  rw [h0] at h
  simpa using h

/-- The three-term recurrence, centred at `s + 1`. -/
lemma A_rec (γ : ℝ) (m s : ℕ) :
    ((s : ℝ) + 2) * A γ m (s + 2) = ((m : ℝ) - s - 1) * A γ m (s + 1) + γ * (2 * m - s) *
        A γ m s := by
  rcases s with _ | s
  · have h := congrArg (fun p ↦ p.coeff 1) (tri_mul_derivative_pow γ m)
    simp only [tri_mul_coeff_one, coeff_C_mul, dtri_mul_coeff_succ, coeff_derivative] at h
    simp only [A]
    push_cast at h ⊢
    linarith
  · have h := congrArg (fun p ↦ p.coeff (s + 2)) (tri_mul_derivative_pow γ m)
    simp only [tri_mul_coeff_add_two, coeff_C_mul, dtri_mul_coeff_succ, coeff_derivative] at h
    simp only [A]
    push_cast at h ⊢
    linarith

lemma A_pos (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (hm : 1 ≤ m) :
    ∀ s : ℕ, s + 1 ≤ m → 0 < A γ m s ∧ 0 < A γ m (s + 1) := by
  intro s
  induction s with
  | zero =>
    intro _
    rw [A_zero, A_one]
    exact ⟨one_pos, by exact_mod_cast hm⟩
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1⟩ := ih (by omega)
    refine ⟨h1, ?_⟩
    have hrec := A_rec γ m k
    have hmk : (1 : ℝ) ≤ (m : ℝ) - k - 1 := by
      have : ((k + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
      push_cast at this; linarith
    have hmk2 : (0 : ℝ) < 2 * m - k := by
      have : ((k : ℕ) : ℝ) + 2 ≤ m := by exact_mod_cast hk
      linarith
    have hk0 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have : 0 < ((k : ℝ) + 2) * A γ m (k + 2) := by
      rw [hrec]
      have := mul_pos (mul_pos hγ hmk2) h0
      nlinarith
    exact pos_of_mul_pos_right this hk0.le

/-- The step of the bracket induction, in the ratios `x = A_r/A_{r-1}` and `y = A_{r+1}/A_r`. -/
lemma bracket_step (m r γ x y : ℝ) (hr : 1 ≤ r) (hrm : r + 1 ≤ m) (hγ : 0 < γ)
    (hγm : 2 * γ ≤ m + 1) (hx : 0 < x)
    (hxy : (r + 1) * x * y = (m - r) * x + γ * (2 * m - r + 1))
    (hlo : (m - r) * x + γ * (2 * m - r + 1) ≤ (r + 1) * x ^ 2)
    (hup : r * x ^ 2 ≤ (m - r + 1) * x + γ * (2 * m - r + 2)) :
    (m - (r + 1)) * y + γ * (2 * m - (r + 1) + 1) ≤ (r + 1 + 1) * y ^ 2 ∧
    (r + 1) * y ^ 2 ≤ (m - (r + 1) + 1) * y + γ * (2 * m - (r + 1) + 2) := by
  have hk : 0 < ((r + 1) * x) ^ 2 := by positivity
  have hu := step_upper m r γ x (by linarith) hγ hx hlo
  have hl := step_lower m r γ x hr hrm hγ hγm hx hlo hup
  dsimp only at hu hl
  rw [← hxy] at hu hl
  constructor
  · have e1 : ((r + 1) * x) ^ 2 * ((m - (r + 1)) * y + γ * (2 * m - (r + 1) + 1))
        = (m - r - 1) * ((r + 1) * x * y) * ((r + 1) * x) + γ * (2 * m - r) *
            ((r + 1) * x) ^ 2 := by
      ring
    have e2 : ((r + 1) * x) ^ 2 * ((r + 1 + 1) * y ^ 2) = (r + 2) * ((r + 1) * x * y) ^ 2 := by ring
    exact le_of_mul_le_mul_left (by rw [e1, e2]; exact hl) hk
  · have e1 : ((r + 1) * x) ^ 2 * ((r + 1) * y ^ 2) = (r + 1) * ((r + 1) * x * y) ^ 2 := by ring
    have e2 : ((r + 1) * x) ^ 2 * ((m - (r + 1) + 1) * y + γ * (2 * m - (r + 1) + 2))
        = (m - r) * ((r + 1) * x * y) * ((r + 1) * x) + γ * (2 * m - r + 1) *
            ((r + 1) * x) ^ 2 := by
      ring
    exact le_of_mul_le_mul_left (by rw [e1, e2]; exact hu) hk

/-- The bracket: for `1 ≤ r ≤ m`, `x_r = A_r/A_{r-1}` satisfies `Q_r(x_r) ≥ 0` and `Q_{r-1}(x_r) ≤
0`. -/
lemma bracket (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (hm : 1 ≤ m) (hγm : 2 * γ ≤ m + 1) :
    ∀ k : ℕ, k + 1 ≤ m →
      let x := A γ m (k + 1) / A γ m k
      ((m : ℝ) - (k + 1)) * x + γ * (2 * m - (k + 1) + 1) ≤ ((k : ℝ) + 1 + 1) * x ^ 2 ∧
      ((k : ℝ) + 1) * x ^ 2 ≤ ((m : ℝ) - (k + 1) + 1) * x + γ * (2 * m - (k + 1) + 2) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [A_zero, A_one, div_one, CharP.cast_eq_zero, zero_add]
    have : (0 : ℝ) ≤ m := by positivity
    constructor <;> nlinarith
  | succ k ih =>
    intro hk
    obtain ⟨hlo, hup⟩ := ih (by omega)
    obtain ⟨h0, h1⟩ := A_pos γ hγ m hm k (by omega)
    obtain ⟨-, h2⟩ := A_pos γ hγ m hm (k + 1) (by omega)
    set x := A γ m (k + 1) / A γ m k with hx
    set y := A γ m (k + 1 + 1) / A γ m (k + 1) with hy
    have hx0 : 0 < x := div_pos h1 h0
    have hkm : ((k : ℝ) + 1) + 1 ≤ m := by
      have : ((k + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
      push_cast at this; linarith
    have hxy : ((k : ℝ) + 1 + 1) * x * y = ((m : ℝ) - (k + 1)) * x + γ * (2 * m - (k + 1) + 1) := by
      have hrec := A_rec γ m k
      rw [hx, hy]
      field_simp
      linarith
    have := bracket_step (m : ℝ) ((k : ℝ) + 1) γ x y (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      hkm hγ hγm hx0 hxy hlo (by linarith)
    push_cast
    convert this using 2

/-- Log-concavity at centres `1, …, m`. -/
lemma lc_low (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (hm : 1 ≤ m) (hγm : 2 * γ ≤ m + 1) (r : ℕ)
    (hr : r + 1 ≤ m) : A γ m r * A γ m (r + 2) ≤ A γ m (r + 1) ^ 2 := by
  obtain ⟨hlo, -⟩ := bracket γ hγ m hm hγm r hr
  obtain ⟨h0, h1⟩ := A_pos γ hγ m hm r hr
  have hrec := A_rec γ m r
  set a0 := A γ m r
  set a1 := A γ m (r + 1)
  set a2 := A γ m (r + 2)
  have hx : a1 / a0 * a0 = a1 := div_mul_cancel₀ a1 h0.ne'
  have key : ((m : ℝ) - (r + 1)) * a1 * a0 + γ * (2 * m - (r + 1) + 1) * a0 ^ 2
      ≤ ((r : ℝ) + 1 + 1) * a1 ^ 2 := by
    have := mul_le_mul_of_nonneg_right hlo (sq_nonneg a0)
    have e1 : (((m : ℝ) - (r + 1)) * (a1 / a0) + γ * (2 * m - (r + 1) + 1)) * a0 ^ 2
        = ((m : ℝ) - (r + 1)) * a1 * a0 + γ * (2 * m - (r + 1) + 1) * a0 ^ 2 := by
      rw [← hx]; field_simp
    have e2 : ((r : ℝ) + 1 + 1) * (a1 / a0) ^ 2 * a0 ^ 2 = ((r : ℝ) + 1 + 1) * a1 ^ 2 := by
      rw [← hx]; field_simp
    linarith
  have : ((r : ℝ) + 2) * (a0 * a2) ≤ ((r : ℝ) + 2) * a1 ^ 2 := by
    have e : ((r : ℝ) + 2) * (a0 * a2) = a0 * (((r : ℝ) + 2) * a2) := by ring
    rw [e, hrec]; nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma natDegree_tri_le (γ : ℝ) : (tri γ).natDegree ≤ 2 := by
  unfold tri
  compute_degree!

lemma reflect_tri (γ : ℝ) : reflect 2 (tri γ) = C γ + X + X ^ 2 := by
  have h1 : (1 : ℝ[X]) = C 1 := rfl
  have hX : (X : ℝ[X]) = X ^ 1 := (pow_one X).symm
  rw [tri, reflect_add, reflect_add, reflect_C_mul_X_pow, h1, reflect_C, hX, reflect_monomial]
  simp [revAt_le]
  ring

lemma reflect_tri_pow (γ : ℝ) (k : ℕ) : reflect (2 * k) (tri γ ^ k) = (C γ + X + X ^ 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, show 2 * (k + 1) = k * 2 + 2 by ring,
      reflect_mul _ _ (natDegree_pow_le_of_le k (natDegree_tri_le γ)) (natDegree_tri_le γ),
      mul_comm k 2, ih, reflect_tri]

lemma coeff_comp_C_mul_X (a : ℝ) (q : ℝ[X]) (j : ℕ) :
    (q.comp (C a * X)).coeff j = a ^ j * q.coeff j := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc,
      ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

/-- The symmetry `A_{2m-j} = γ^{m-j} A_j`. -/
lemma A_sym (γ : ℝ) (hγ : γ ≠ 0) (m j : ℕ) (hj : j ≤ m) :
    A γ m (2 * m - j) = γ ^ (m - j) * A γ m j := by
  have hc : (C γ + X + X ^ 2).comp (C γ * X) = C γ * tri γ := by
    simp only [add_comp, C_comp, X_comp, X_pow_comp, tri]
    rw [mul_pow, ← C_pow]; simp only [map_pow]; ring
  have h := congrArg (fun p ↦ p.coeff j) (congrArg (fun q ↦ q.comp (C γ * X)) (reflect_tri_pow γ m))
  rw [coeff_comp_C_mul_X, coeff_reflect, revAt_le (by omega), pow_comp, hc, mul_pow, ← C_pow,
    coeff_C_mul] at h
  -- h : γ^j * A(2m - j) = γ^m * A j
  have hm : γ ^ m = γ ^ j * γ ^ (m - j) := by rw [← pow_add]; congr 1; omega
  rw [hm, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero j hγ) h

/-- **Lemma 7.4.** For `m ≥ 1` and `0 < γ ≤ (m+1)/2`, `(1 + t + γ t^2)^m` is log-concave. -/
theorem trinomial_lcIneq (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) (hγ : 0 < γ) (hγm : γ ≤ (m + 1) / 2) :
    LCIneq ((1 + X + C γ * X ^ 2) ^ m) := by
  have hγm' : 2 * γ ≤ m + 1 := by linarith
  intro r
  change A γ m r * A γ m (r + 2) ≤ A γ m (r + 1) ^ 2
  rcases le_or_gt (r + 1) m with h | h
  · exact lc_low γ hγ m hm hγm' r h
  rcases le_or_gt (2 * m) (r + 1) with h2 | h2
  · have hdeg : (tri γ ^ m).natDegree < r + 2 :=
      lt_of_le_of_lt (natDegree_pow_le_of_le m (natDegree_tri_le γ)) (by omega)
    have : A γ m (r + 2) = 0 := coeff_eq_zero_of_natDegree_lt hdeg
    rw [this, mul_zero]; positivity
  · -- centre r + 1 = 2m - c with 1 ≤ c ≤ m - 1
    obtain ⟨c, hc⟩ : ∃ c, r + 1 + c = 2 * m := ⟨2 * m - (r + 1), by omega⟩
    have hc1 : 1 ≤ c := by omega
    have hcm : c + 1 ≤ m := by omega
    have e0 : A γ m r = γ ^ (m - (c + 1)) * A γ m (c + 1) := by
      rw [← A_sym γ hγ.ne' m (c + 1) hcm]; congr 1; omega
    have e1 : A γ m (r + 1) = γ ^ (m - c) * A γ m c := by
      rw [← A_sym γ hγ.ne' m c (by omega)]; congr 1; omega
    have e2 : A γ m (r + 2) = γ ^ (m - (c - 1)) * A γ m (c - 1) := by
      rw [← A_sym γ hγ.ne' m (c - 1) (by omega)]; congr 1; omega
    have low := lc_low γ hγ m hm hγm' (c - 1) (by omega)
    rw [show c - 1 + 1 = c by omega, show c - 1 + 2 = c + 1 by omega] at low
    have hp : γ ^ (m - (c + 1)) * γ ^ (m - (c - 1)) = (γ ^ (m - c)) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [e0, e1, e2]
    have hg : 0 ≤ (γ ^ (m - c)) ^ 2 := sq_nonneg _
    calc γ ^ (m - (c + 1)) * A γ m (c + 1) * (γ ^ (m - (c - 1)) * A γ m (c - 1))
        = (γ ^ (m - c)) ^ 2 * (A γ m (c - 1) * A γ m (c + 1)) := by rw [← hp]; ring
      _ ≤ (γ ^ (m - c)) ^ 2 * A γ m c ^ 2 := mul_le_mul_of_nonneg_left low hg
      _ = (γ ^ (m - c) * A γ m c) ^ 2 := by ring

end HLUnimodal
