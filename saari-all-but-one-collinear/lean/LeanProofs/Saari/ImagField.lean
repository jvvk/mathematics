import LeanProofs.Saari.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The equations in complex and in imaginary time

A state is a quadruple `(Z, W, Z', W')` of lists. For the real motion `Z = q` and `W` is the
complex conjugate of `q`. In imaginary time the lists are real and the force changes sign.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Quadruples of lists with entries in `K`. -/
abbrev State (B K : Type*) := (B → K) × (B → K) × (B → K) × (B → K)

/-- The force on real lists. -/
noncomputable def rforce (m : B → ℝ) (Z W : B → ℝ) (i : B) : ℝ :=
  ∑ j, m j * (Z j - Z i) * ((Z j - Z i) * (W j - W i)) ^ (-(3 / 2) : ℝ)

/-- The force on complex lists. -/
noncomputable def cforce (m : B → ℝ) (Z W : B → ℂ) (i : B) : ℂ :=
  ∑ j, (m j : ℂ) * (Z j - Z i) * ((Z j - Z i) * (W j - W i)) ^ (-(3 / 2) : ℂ)

/-- The field for the imaginary time variable. -/
noncomputable def rfield (m : B → ℝ) (y : State B ℝ) : State B ℝ :=
  (y.2.2.1, y.2.2.2, -rforce m y.1 y.2.1, -rforce m y.2.1 y.1)

/-- The field for complex time. -/
noncomputable def cfield (m : B → ℝ) (y : State B ℂ) : State B ℂ :=
  (y.2.2.1, y.2.2.2, cforce m y.1 y.2.1, cforce m y.2.1 y.1)

/-- Real states whose two lists have the same strict order. -/
def ordered (B : Type*) : Set (State B ℝ) :=
  {y | ∀ i j, i ≠ j → 0 < (y.1 j - y.1 i) * (y.2.1 j - y.2.1 i)}

/-- An imaginary-time state as a complex state. -/
noncomputable def toComplex (y : State B ℝ) : State B ℂ :=
  (fun i ↦ (y.1 i : ℂ), fun i ↦ (y.2.1 i : ℂ), fun i ↦ -I * (y.2.2.1 i : ℂ),
    fun i ↦ -I * (y.2.2.2 i : ℂ))

omit [DecidableEq B] in
lemma isOpen_ordered : IsOpen (ordered B) := by
  simp only [ordered, Set.setOf_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop)

omit [DecidableEq B] in
lemma analyticAt_cforce {m : B → ℝ} {f g : State B ℂ → B → ℂ} {y : State B ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun x ↦ f x i) y) (hg : ∀ i, AnalyticAt ℂ (fun x ↦ g x i) y)
    (h : ∀ i j, i ≠ j → (f y j - f y i) * (g y j - g y i) ∈ slitPlane) (i : B) :
    AnalyticAt ℂ (fun x ↦ cforce m (f x) (g x) i) y := by
  unfold cforce
  refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simpa using analyticAt_const
  exact (analyticAt_const.mul ((hf j).sub (hf i))).mul
    ((((hf j).sub (hf i)).mul ((hg j).sub (hg i))).cpow analyticAt_const (h i j hij))

omit [DecidableEq B] in
lemma analyticAt_cfield {m : B → ℝ} {y : State B ℂ}
    (h : ∀ i j, i ≠ j → (y.1 j - y.1 i) * (y.2.1 j - y.2.1 i) ∈ slitPlane) :
    AnalyticAt ℂ (cfield m) y := by
  have p1 : ∀ i, AnalyticAt ℂ (fun x : State B ℂ ↦ x.1 i) y := fun i ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B ↦ ℂ) i).comp
      (ContinuousLinearMap.fst ℂ _ _)).analyticAt y
  have p2 : ∀ i, AnalyticAt ℂ (fun x : State B ℂ ↦ x.2.1 i) y := fun i ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B ↦ ℂ) i).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt y
  have p3 : AnalyticAt ℂ (fun x : State B ℂ ↦ x.2.2) y :=
    ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt y
  have f1 : AnalyticAt ℂ (fun x : State B ℂ ↦ cforce m x.1 x.2.1) y :=
    analyticAt_pi_iff.2 (analyticAt_cforce p1 p2 h)
  have f2 : AnalyticAt ℂ (fun x : State B ℂ ↦ cforce m x.2.1 x.1) y :=
    analyticAt_pi_iff.2 (analyticAt_cforce p2 p1 fun i j hij ↦ by rw [mul_comm]; exact h i j hij)
  exact (analyticAt_fst.comp p3).prod ((analyticAt_snd.comp p3).prod (f1.prod f2))

omit [DecidableEq B] in
lemma contDiffOn_rfield (m : B → ℝ) : ContDiffOn ℝ 1 (rfield m) (ordered B) := by
  have key : ∀ f g : State B ℝ → B → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∀ y ∈ ordered B, ∀ i j, i ≠ j → 0 < (f y j - f y i) * (g y j - g y i)) →
      ContDiffOn ℝ 1 (fun y ↦ rforce m (f y) (g y)) (ordered B) := by
    intro f g hf hg h
    rw [contDiffOn_pi]
    intro i
    unfold rforce
    refine ContDiffOn.sum fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simpa using contDiffOn_const
    have d1 : ContDiff ℝ 1 fun y ↦ f y j - f y i := (contDiff_pi.1 hf j).sub (contDiff_pi.1 hf i)
    have d2 : ContDiff ℝ 1 fun y ↦ g y j - g y i := (contDiff_pi.1 hg j).sub (contDiff_pi.1 hg i)
    exact (contDiff_const.mul d1).contDiffOn.mul
      ((d1.mul d2).contDiffOn.rpow_const_of_ne fun y hy ↦ (h y hy i j hij).ne')
  have a1 := key (fun y ↦ y.1) (fun y ↦ y.2.1) (by fun_prop) (by fun_prop) fun y hy ↦ hy
  have a2 := key (fun y ↦ y.2.1) (fun y ↦ y.1) (by fun_prop) (by fun_prop) fun y hy i j hij ↦ by
    rw [mul_comm]; exact hy i j hij
  have c1 : ContDiffOn ℝ 1 (fun y : State B ℝ ↦ y.2.2.1) (ordered B) := by fun_prop
  have c2 : ContDiffOn ℝ 1 (fun y : State B ℝ ↦ y.2.2.2) (ordered B) := by fun_prop
  exact c1.prodMk (c2.prodMk (a1.neg.prodMk a2.neg))

omit [DecidableEq B] in
lemma cforce_ofReal {m : B → ℝ} {Z W : B → ℝ}
    (h : ∀ i j, i ≠ j → 0 < (Z j - Z i) * (W j - W i)) (i : B) :
    cforce m (fun i ↦ (Z i : ℂ)) (fun i ↦ (W i : ℂ)) i = (rforce m Z W i : ℂ) := by
  unfold cforce rforce
  push_cast
  refine sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp
  rw [Complex.ofReal_cpow (h i j hij).le]; push_cast; rfl

/-- Components of the derivative of a curve of states. -/
lemma hasDerivAt_state {K : Type*} [NontriviallyNormedField K] [NormedSpace ℝ K]
    {y : ℝ → State B K} {d : State B K} {t : ℝ} :
    HasDerivAt y d t ↔ (∀ i, HasDerivAt (fun r ↦ (y r).1 i) (d.1 i) t) ∧
      (∀ i, HasDerivAt (fun r ↦ (y r).2.1 i) (d.2.1 i) t) ∧
      (∀ i, HasDerivAt (fun r ↦ (y r).2.2.1 i) (d.2.2.1 i) t) ∧
      (∀ i, HasDerivAt (fun r ↦ (y r).2.2.2 i) (d.2.2.2 i) t) := by
  simp only [← hasDerivAt_pi]
  constructor
  · intro h
    have h1 := h.hasFDerivAt.fst.hasDerivAt
    have h2 := h.hasFDerivAt.snd
    refine ⟨by simpa using h1, by simpa using h2.fst.hasDerivAt,
      by simpa using h2.snd.fst.hasDerivAt, by simpa using h2.snd.snd.hasDerivAt⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))

omit [DecidableEq B] in
/-- An imaginary-time solution solves the complex equation multiplied by `i`. -/
lemma hasDerivAt_toComplex {m : B → ℝ} {y : ℝ → State B ℝ} {t : ℝ}
    (h : HasDerivAt y (rfield m (y t)) t) (ho : y t ∈ ordered B) :
    HasDerivAt (fun r ↦ toComplex (y r)) (I • cfield m (toComplex (y t))) t := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hasDerivAt_state.1 h
  refine hasDerivAt_state.2 ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (h1 i).ofReal_comp.congr_deriv ?_
    simp [cfield, toComplex, rfield, ← mul_assoc]
  · refine (h2 i).ofReal_comp.congr_deriv ?_
    simp [cfield, toComplex, rfield, ← mul_assoc]
  · refine ((h3 i).ofReal_comp.const_mul (-I)).congr_deriv ?_
    have := cforce_ofReal (m := m) ho i
    simp only [cfield, toComplex, rfield, Prod.smul_mk, Pi.smul_apply, smul_eq_mul, this,
      Pi.neg_apply]
    push_cast; ring
  · refine ((h4 i).ofReal_comp.const_mul (-I)).congr_deriv ?_
    have := cforce_ofReal (m := m) (Z := (y t).2.1) (W := (y t).1)
      (fun i j hij ↦ by rw [mul_comm]; exact ho i j hij) i
    simp only [cfield, toComplex, rfield, Prod.smul_mk, Pi.smul_apply, smul_eq_mul, this,
      Pi.neg_apply]
    push_cast; ring

/-- The state of the real motion. -/
noncomputable def motionState (q v : B → ℂ) : State B ℂ :=
  (q, fun i ↦ conj (q i), v, fun i ↦ conj (v i))

lemma cforce_motion {m : B → ℝ} {p f : B → ℂ} (h : newton m p f) (i : B) :
    cforce m p (fun i ↦ conj (p i)) i = f i ∧
      cforce m (fun i ↦ conj (p i)) p i = conj (f i) := by
  have hpow (d : ℂ) : (d * conj d) ^ (-(3 / 2) : ℂ) = ((‖d‖⁻¹ ^ 3 : ℝ) : ℂ) ∨ d = 0 := by
    rcases eq_or_ne d 0 with h0 | h0
    · exact Or.inr h0
    left
    have hn : 0 < ‖d‖ := norm_pos_iff.2 h0
    have e : (-(3 / 2) : ℂ) = ((-(3 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e, ← Complex.ofReal_cpow (sq_nonneg _),
      ← Real.rpow_natCast ‖d‖ 2, ← Real.rpow_mul hn.le, inv_pow, ← Real.rpow_natCast ‖d‖ 3,
      ← Real.rpow_neg hn.le]
    norm_num
  have e1 : f i = ∑ j, (m j : ℂ) * (p j - p i) * ((‖p j - p i‖⁻¹ ^ 3 : ℝ) : ℂ) := by
    rw [h i, ← Finset.add_sum_erase univ _ (mem_univ i)]
    simp only [sub_self, mul_zero, zero_mul, zero_add]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast; rw [div_eq_mul_inv, inv_pow]
  constructor
  · rw [e1]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← map_sub]
    rcases hpow (p j - p i) with h1 | h1
    · rw [h1]
    · rw [h1]; simp
  · rw [e1, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← map_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      mul_comm (conj (p j - p i))  (p j - p i)]
    rcases hpow (p j - p i) with h1 | h1
    · rw [h1]
    · rw [h1]; simp

lemma hasDerivAt_motionState {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ}
    (h : Solution m s q v a) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun r ↦ motionState (q r) (v r)) (cfield m (motionState (q t) (v t))) t := by
  have hc {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun r ↦ conj (f r)) (conj f') t := by
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf)
  refine hasDerivAt_state.2 ⟨h.position t ht, fun i ↦ hc (h.position t ht i), fun i ↦ ?_,
    fun i ↦ ?_⟩
  · refine (h.velocity t ht i).congr_deriv ?_
    exact (cforce_motion (h.equation t ht) i).1.symm
  · refine (hc (h.velocity t ht i)).congr_deriv ?_
    exact (cforce_motion (h.equation t ht) i).2.symm

end Saari
