import LeanProofs.Saari.Statement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Conservation laws for motions of constant inertia

For a solution of constant inertia `I`: the potential `U` and the angular momentum `H` are constant,
the squared speed equals `U`, and `H ^ 2 ≤ I * U`. Equality forces a uniform rotation.
-/

open Finset Complex

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ}

local notation "⟪" x ", " y "⟫" => inner ℝ (x : ℂ) (y : ℂ)

/-- The potential, each pair counted once; the terms with `i = j` are zero. -/
noncomputable def potential (m : B → ℝ) (p : B → ℂ) : ℝ :=
  (∑ i, ∑ j, m i * m j * ‖p j - p i‖⁻¹) / 2

/-- Angular momentum about zero. -/
noncomputable def angular (m : B → ℝ) (p u : B → ℂ) : ℝ := ∑ i, m i * ⟪I * p i, u i⟫

/-- The mass inner product. -/
noncomputable def pairing (m : B → ℝ) (p u : B → ℂ) : ℝ := ∑ i, m i * ⟪p i, u i⟫

omit [DecidableEq B] in
lemma pairing_self (p : B → ℂ) : pairing m p p = inertia m p := by
  simp [pairing, inertia]

lemma newton_apply {p f : B → ℂ} (h : newton m p f) (i : B) :
    f i = ∑ j, (m j * (‖p j - p i‖⁻¹) ^ 3) • (p j - p i) := by
  rw [h i, ← Finset.add_sum_erase univ _ (mem_univ i)]
  simp only [sub_self, smul_zero, zero_add]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Complex.real_smul]; push_cast; rw [div_eq_mul_inv]; ring

/-- Forces come in opposite pairs. -/
lemma pairing_force {p f : B → ℂ} (h : newton m p f) (u : B → ℂ) :
    pairing m u f = -(∑ i, ∑ j, m i * m j * (‖p j - p i‖⁻¹) ^ 3 * ⟪p j - p i, u j - u i⟫) / 2 := by
  have e1 : pairing m u f = ∑ i, ∑ j, m i * m j * (‖p j - p i‖⁻¹) ^ 3 * ⟪p j - p i, u i⟫ := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [newton_apply h i, inner_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, real_inner_comm]; ring
  have e2 : pairing m u f = -∑ i, ∑ j, m i * m j * (‖p j - p i‖⁻¹) ^ 3 * ⟪p j - p i, u j⟫ := by
    rw [e1, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (p i) (p j), ← neg_sub (p j) (p i), inner_neg_left]; ring
  have e3 : ∑ i, ∑ j, m i * m j * (‖p j - p i‖⁻¹) ^ 3 * ⟪p j - p i, u j - u i⟫
      = (∑ i, ∑ j, m i * m j * (‖p j - p i‖⁻¹) ^ 3 * ⟪p j - p i, u j⟫)
        - ∑ i, ∑ j, m i * m j * (‖p j - p i‖⁻¹) ^ 3 * ⟪p j - p i, u i⟫ := by
    simp only [← sum_sub_distrib, inner_sub_right, mul_sub]
  rw [e3]; linarith

lemma pairing_position_force {p f : B → ℂ} (h : newton m p f) :
    pairing m p f = -potential m p := by
  rw [pairing_force h, potential, neg_div]
  congr 2
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖p j - p i‖ 0 with h0 | h0
  · simp [h0]
  · field_simp

lemma torque_zero {p f : B → ℂ} (h : newton m p f) : angular m p f = 0 := by
  have : angular m p f = pairing m (fun i ↦ I * p i) f := rfl
  rw [this, pairing_force h]
  have : ∀ i j, ⟪p j - p i, I * p j - I * p i⟫ = 0 := fun i j ↦ by
    simp [Complex.inner]; ring
  simp [this]

lemma hasDerivAt_potential {p : ℝ → B → ℂ} {u : B → ℂ} {f : B → ℂ} {t : ℝ}
    (hp : ∀ i, HasDerivAt (fun r ↦ p r i) (u i) t) (hi : Function.Injective (p t))
    (h : newton m (p t) f) :
    HasDerivAt (fun r ↦ potential m (p r)) (pairing m u f) t := by
  rw [pairing_force h]
  have key : ∀ i j, HasDerivAt (fun r ↦ m i * m j * ‖p r j - p r i‖⁻¹)
      (-(m i * m j * (‖p t j - p t i‖⁻¹) ^ 3 * ⟪p t j - p t i, u j - u i⟫)) t := by
    intro i j
    rcases eq_or_ne j i with rfl | hij
    · simpa using hasDerivAt_const t (0 : ℝ)
    have hne : p t j - p t i ≠ 0 := sub_ne_zero.2 fun e ↦ hij (hi e)
    have hn : ‖p t j - p t i‖ ≠ 0 := norm_ne_zero_iff.2 hne
    have h2 : HasDerivAt (fun r ↦ ‖p r j - p r i‖ ^ 2) (2 * ⟪p t j - p t i, u j - u i⟫) t :=
      ((hp j).sub (hp i)).norm_sq
    have h3 : HasDerivAt (fun r ↦ ‖p r j - p r i‖)
        (2 * ⟪p t j - p t i, u j - u i⟫ / (2 * √(‖p t j - p t i‖ ^ 2))) t := by
      have := h2.sqrt (pow_ne_zero 2 hn)
      simpa only [Real.sqrt_sq (norm_nonneg _)] using this
    refine ((h3.inv hn).const_mul (m i * m j)).congr_deriv ?_
    rw [Real.sqrt_sq (norm_nonneg _)]; field_simp
  have := (HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ univ) ↦ key i j).div_const 2
  refine this.congr_deriv ?_
  simp only [sum_neg_distrib]

omit [DecidableEq B] in
lemma hasDerivAt_pairing {p u : ℝ → B → ℂ} {p' u' : B → ℂ} {t : ℝ}
    (hp : ∀ i, HasDerivAt (fun r ↦ p r i) (p' i) t)
    (hu : ∀ i, HasDerivAt (fun r ↦ u r i) (u' i) t) :
    HasDerivAt (fun r ↦ pairing m (p r) (u r)) (pairing m (p t) u' + pairing m p' (u t)) t := by
  have := HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦
    (((hp i).inner ℝ (hu i)).const_mul (m i))
  refine this.congr_deriv ?_
  simp only [pairing, ← sum_add_distrib, mul_add]

omit [DecidableEq B] in
lemma pairing_comm (p u : B → ℂ) : pairing m p u = pairing m u p :=
  sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

/-- A function with zero derivative on the time interval is constant there. -/
lemma Solution.const (h : Solution m s q v a) {f : ℝ → ℝ}
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t r : ℝ} (ht : t ∈ s) (hr : r ∈ s) : f t = f r :=
  h.interval.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have := (hf x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (h.domain.uniqueDiffWithinAt hx)
      rw [this]; ext; simp) ht hr

/-- The angular momentum is constant. -/
theorem Solution.angular_const (h : Solution m s q v a) {t r : ℝ} (ht : t ∈ s) (hr : r ∈ s) :
    angular m (q t) (v t) = angular m (q r) (v r) := by
  refine h.const (f := fun t ↦ angular m (q t) (v t)) (fun x hx ↦ ?_) ht hr
  have := hasDerivAt_pairing (m := m) (p := fun r i ↦ I * q r i) (p' := fun i ↦ I * v x i)
    (fun i ↦ (h.position x hx i).const_mul I) (h.velocity x hx)
  refine this.congr_deriv ?_
  have e1 : pairing m (fun i ↦ I * q x i) (a x) = 0 := torque_zero (h.equation x hx)
  have e2 : pairing m (fun i ↦ I * v x i) (v x) = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    simp [Complex.inner]; ring_nf; simp
  rw [e1, e2, add_zero]

section ConstantInertia

variable (h : Solution m s q v a) (hI : ∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r))
include h hI

/-- Positions and velocities are orthogonal. -/
theorem pairing_position_velocity {t : ℝ} (ht : t ∈ s) : pairing m (q t) (v t) = 0 := by
  have h1 := hasDerivAt_pairing (m := m) (h.position t ht) (h.position t ht)
  have h2 : HasDerivAt (fun r ↦ pairing m (q r) (q r)) 0 t := by
    refine (hasDerivAt_const t (inertia m (q t))).congr_of_eventuallyEq ?_
    filter_upwards [h.domain.mem_nhds ht] with r hr
    rw [pairing_self, hI r hr t ht]
  have := h1.unique h2
  rw [pairing_comm (v t)] at this; linarith

/-- Twice the kinetic energy equals the potential. -/
theorem speed_eq_potential {t : ℝ} (ht : t ∈ s) : inertia m (v t) = potential m (q t) := by
  have h1 := hasDerivAt_pairing (m := m) (h.position t ht) (h.velocity t ht)
  have h2 : HasDerivAt (fun r ↦ pairing m (q r) (v r)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h.domain.mem_nhds ht] with r hr
    exact pairing_position_velocity h hI hr
  have := h1.unique h2
  rw [pairing_self, pairing_position_force (h.equation t ht)] at this; linarith

/-- The potential is constant. -/
theorem potential_const {t r : ℝ} (ht : t ∈ s) (hr : r ∈ s) :
    potential m (q t) = potential m (q r) := by
  refine h.const (f := fun t ↦ potential m (q t)) (fun x hx ↦ ?_) ht hr
  have h1 := hasDerivAt_potential (h.position x hx) (h.regular x hx) (h.equation x hx)
  have h2 : HasDerivAt (fun r ↦ potential m (q r)) (2 * pairing m (v x) (a x)) x := by
    have := hasDerivAt_pairing (m := m) (h.velocity x hx) (h.velocity x hx)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [pairing_comm (a x)]; ring
    · filter_upwards [h.domain.mem_nhds hx] with r hr
      rw [pairing_self, speed_eq_potential h hI hr]
  have := h1.unique h2
  exact h1.congr_deriv (by linarith)

end ConstantInertia

omit [DecidableEq B] in
/-- The square behind the Cauchy-Schwarz inequality `H ^ 2 ≤ I * U`. -/
lemma inertia_sub_rotation (p u : B → ℂ) (ω : ℝ) :
    inertia m (fun i ↦ u i - ω * (I * p i))
      = inertia m u - 2 * ω * angular m p u + ω ^ 2 * inertia m p := by
  simp only [inertia, angular, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.inner]
  simp; ring

omit [DecidableEq B] in
lemma inertia_nonneg (hm : ∀ i, 0 < m i) (p : B → ℂ) : 0 ≤ inertia m p :=
  sum_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _)

omit [DecidableEq B] in
lemma eq_zero_of_inertia (hm : ∀ i, 0 < m i) {p : B → ℂ} (h : inertia m p = 0) (i : B) :
    p i = 0 := by
  have := (sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg ‖p i‖)).1 h i
    (mem_univ i)
  simpa [(hm i).ne'] using this

omit [DecidableEq B] in
theorem angular_sq_le (hm : ∀ i, 0 < m i) (p u : B → ℂ) :
    angular m p u ^ 2 ≤ inertia m p * inertia m u := by
  rcases (inertia_nonneg hm p).eq_or_lt with h0 | h0
  · have : ∀ i, p i = 0 := eq_zero_of_inertia hm h0.symm
    simp [angular, inertia, this]
  have := inertia_nonneg hm (fun i ↦ u i - (angular m p u / inertia m p : ℝ) * (I * p i))
  rw [inertia_sub_rotation] at this
  have e : inertia m p * (inertia m u - 2 * (angular m p u / inertia m p) * angular m p u
      + (angular m p u / inertia m p) ^ 2 * inertia m p)
      = inertia m p * inertia m u - angular m p u ^ 2 := by field_simp; ring
  have := mul_nonneg h0.le this
  rw [e] at this; linarith

/-- Equality at every time forces a uniform rotation. -/
theorem uniform_rotation_of_equality [Nontrivial B] (h : Solution m s q v a)
    (hI : ∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r))
    (hC : ∃ t ∈ s, angular m (q t) (v t) ^ 2 = inertia m (q t) * potential m (q t)) :
    ∃ ω : ℝ, ∀ t ∈ s, ∀ r ∈ s, ∀ i,
      q t i = Complex.exp ((ω : ℂ) * Complex.I * ((t : ℂ) - (r : ℂ))) * q r i := by
  obtain ⟨t₀, ht₀, hC⟩ := hC
  set J := inertia m (q t₀) with hJ
  set H := angular m (q t₀) (v t₀) with hH
  have hpos : 0 < J := by
    refine (inertia_nonneg h.positive _).lt_of_ne fun e ↦ ?_
    obtain ⟨x, y, hxy⟩ := exists_pair_ne B
    have := eq_zero_of_inertia h.positive e.symm
    exact hxy (h.regular t₀ ht₀ ((this x).trans (this y).symm))
  have hv : ∀ t ∈ s, ∀ i, v t i = (H / J : ℝ) * (I * q t i) := by
    intro t ht i
    have e := inertia_sub_rotation (m := m) (q t) (v t) (H / J)
    rw [h.angular_const ht ht₀, speed_eq_potential h hI ht, potential_const h hI ht ht₀,
      hI t ht t₀ ht₀, ← hJ, ← hH] at e
    have e0 : potential m (q t₀) - 2 * (H / J) * H + (H / J) ^ 2 * J = 0 := by
      field_simp; linarith
    exact sub_eq_zero.1 (eq_zero_of_inertia h.positive (e.trans e0) i)
  refine ⟨H / J, fun t ht r hr i ↦ ?_⟩
  set c : ℂ := (H / J : ℝ) * I with hc
  have hd : ∀ x ∈ s, HasDerivAt (fun x : ℝ ↦ Complex.exp (-c * x) * q x i) 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-c * x)) (Complex.exp (-c * x) * (-c * 1)) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)).cexp
    refine (h1.mul (h.position x hx i)).congr_deriv ?_
    rw [hv x hx i, hc]; ring
  have key : Complex.exp (-c * t) * q t i = Complex.exp (-c * r) * q r i :=
    h.interval.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have := (hd x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (h.domain.uniqueDiffWithinAt hx)
        rw [this]; ext; simp) ht hr
  have e2 : q t i = Complex.exp (c * t) * (Complex.exp (-c * t) * q t i) := by
    rw [← mul_assoc, ← Complex.exp_add]; simp
  rw [e2, key, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

end Saari
