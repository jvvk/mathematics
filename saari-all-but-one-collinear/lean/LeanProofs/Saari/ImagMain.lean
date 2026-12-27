import LeanProofs.Saari.Conservation
import LeanProofs.Saari.GlobalSolution
import LeanProofs.Saari.Transfer
import LeanProofs.Saari.ImagGeometry
import LeanProofs.Saari.ImagBound

/-!
# The imaginary-time argument at a perpendicular crossing

At time `t₀` all bodies are on the real axis with purely imaginary velocities, and all bodies but
`o` are collinear at every time. Then `H ^ 2 = I U`.
-/

open Finset Set Filter Topology Complex
open scoped ComplexConjugate RealInnerProductSpace

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ}

/-- The identities that pass from real to imaginary time. -/
structure Identities (m : B → ℝ) (o : B) (J : ℝ) (Z W : B → ℝ) : Prop where
  product : dot m Z W = J
  centreZ : ∑ i, m i * Z i = 0
  centreW : ∑ i, m i * W i = 0
  collinear : ∀ i j n, i ≠ o → j ≠ o → n ≠ o →
    (Z j - Z i) * (W n - W i) = (Z n - Z i) * (W j - W i)

/-- Data at the crossing. -/
structure Crossing (m : B → ℝ) (s : Set ℝ) (q v a : ℝ → B → ℂ) (o : B) (t₀ : ℝ) (J : ℝ)
    (X β : B → ℝ) : Prop where
  solution : Solution m s q v a
  mem : t₀ ∈ s
  inertia : ∀ t ∈ s, inertia m (q t) = J
  line : ∀ t ∈ s, ∀ i j n, i ≠ o → j ≠ o → n ≠ o →
    (q t j - q t i) * conj (q t n - q t i) = (q t n - q t i) * conj (q t j - q t i)
  position : ∀ i, q t₀ i = X i
  velocity : ∀ i, v t₀ i = I * β i

/-- The initial state in imaginary time. -/
def start (X β : B → ℝ) : State B ℝ := (X, X, -β, β)

lemma identities_of_crossing {o : B} {t₀ J : ℝ} {X β : B → ℝ} (h : Crossing m s q v a o t₀ J X β)
    {τ : ℝ} (hτ : 0 < τ) {y : ℝ → State B ℝ} (hy0 : y 0 = start X β)
    (hy : ∀ t ∈ Set.Ioo (-τ) τ, HasDerivAt y (rfield m (y t)) t ∧ y t ∈ ordered B) :
    ∀ t ∈ Set.Ioo (-τ) τ, Identities m o J (y t).1 (y t).2.1 := by
  set yr : ℝ → State B ℂ := fun t ↦ motionState (q (t₀ + t)) (v (t₀ + t)) with hyr
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t₀ + t ∈ s := by
    have hc : ContinuousAt (fun t : ℝ ↦ t₀ + t) 0 := by fun_prop
    exact hc.eventually_mem (by simpa using h.solution.domain.mem_nhds h.mem)
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt yr (cfield m (yr t)) t := by
    filter_upwards [hnear] with t ht
    exact (hasDerivAt_motionState h.solution ht).comp_const_add t₀ t
  have h0 : yr 0 = toComplex (y 0) := by
    rw [hy0]
    simp only [hyr, add_zero, motionState, toComplex, start, Pi.neg_apply]
    refine Prod.ext (funext h.position) (Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
    · simp [h.position i]
    · simp [h.velocity i]
    · simp [h.velocity i]
  have hi : ∀ t ∈ Set.Ioo (-τ) τ, HasDerivAt (fun r ↦ toComplex (y r))
      (I • cfield m (toComplex (y t))) t ∧ AnalyticAt ℂ (cfield m) (toComplex (y t)) :=
    fun t ht ↦ ⟨hasDerivAt_toComplex (hy t ht).1 (hy t ht).2, analyticAt_cfield fun i j hij ↦ by
      have := (hy t ht).2 i j hij
      simp only [toComplex]
      rw [← ofReal_sub, ← ofReal_sub, ← ofReal_mul, ofReal_mem_slitPlane]; exact this⟩
  have transfer (G : State B ℂ → ℂ) (hG : Differentiable ℂ G)
      (hz : ∀ t ∈ s, G (motionState (q t) (v t)) = 0) :
      ∀ t ∈ Set.Ioo (-τ) τ, G (toComplex (y t)) = 0 :=
    identity_transfer (yi := fun r ↦ toComplex (y r)) hτ hG hr h0 hi
      (hnear.mono fun t ht ↦ hz _ ht)
  have t1 := transfer (fun x ↦ (∑ i, (m i : ℂ) * (x.1 i * x.2.1 i)) - J) (by fun_prop)
    (fun t ht ↦ by
      have := h.inertia t ht
      rw [← this, Saari.inertia]
      simp only [motionState, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring)
  have t2 := transfer (fun x ↦ ∑ i, (m i : ℂ) * x.1 i) (by fun_prop) h.solution.centered
  have t3 := transfer (fun x ↦ ∑ i, (m i : ℂ) * x.2.1 i) (by fun_prop) (fun t ht ↦ by
      have := congrArg conj (h.solution.centered t ht)
      simpa [motionState, map_sum] using this)
  intro t ht
  refine ⟨?_, ?_, ?_, fun i j n hi hj hn ↦ ?_⟩
  · have := t1 t ht
    simp only [toComplex] at this
    rw [sub_eq_zero] at this
    unfold dot; exact_mod_cast this
  · have := t2 t ht; simp only [toComplex] at this; exact_mod_cast this
  · have := t3 t ht; simp only [toComplex] at this; exact_mod_cast this
  · have := transfer (fun x ↦ (x.1 j - x.1 i) * (x.2.1 n - x.2.1 i)
        - (x.1 n - x.1 i) * (x.2.1 j - x.2.1 i)) (by fun_prop) (fun t ht ↦ by
      have := h.line t ht i j n hi hj hn
      simp only [motionState, ← map_sub]; rw [this]; ring) t ht
    simp only [toComplex] at this
    rw [sub_eq_zero] at this; exact_mod_cast this

/-- Bounds for the gaps that hold as long as the imaginary-time solution exists, with constants
that do not depend on the length of the interval. -/
theorem imag_bounds {k l : B} (hkl : k ≠ l) {o : B} {t₀ J : ℝ} {X β : B → ℝ}
    (h : Crossing m s q v a o t₀ J X β) :
    ∃ δ Λ : ℝ, 0 < δ ∧ 0 < Λ ∧ (∀ i j, i ≠ j → δ ≤ gap X X i j) ∧
      ∀ τ : ℝ, 0 < τ → ∀ y : ℝ → State B ℝ, y 0 = start X β →
      (∀ t ∈ Set.Ioo (-τ) τ, HasDerivAt y (rfield m (y t)) t ∧ y t ∈ ordered B) →
      ∀ t ∈ Set.Ioo (-τ) τ, Identities m o J (y t).1 (y t).2.1 ∧
        rpotential m (y t).1 (y t).2.1 = rpotential m X X ∧
        dot m (y t).1 (y t).2.2.2 = dot m X β ∧
        (∀ i j, i ≠ j → δ ≤ gap (y t).1 (y t).2.1 i j) ∧
        (∀ i j, i ≠ j → gap (y t).1 (y t).2.1 i j ≤ Λ) := by
  have hm := h.solution.positive
  have hinj : ∀ i j, i ≠ j → 0 < gap X X i j := fun i j hij ↦ by
    refine mul_self_pos.2 (sub_ne_zero.2 fun e ↦ hij ?_)
    refine h.solution.regular t₀ h.mem ?_
    rw [h.position, h.position, e]
  set U := rpotential m X X with hUdef
  have hU0 : 0 < U := (gap_lower hm hinj hkl).2
  have hJ0 : 0 ≤ J := h.inertia t₀ h.mem ▸ inertia_nonneg hm _
  haveI : Nonempty B := ⟨o⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min m
  set μ := m i₀ with hμ
  have hμ0 : 0 < μ := hm i₀
  set M := ∑ i, m i with hM
  have hM0 : 0 < M := sum_pos (fun i _ ↦ hm i) ⟨o, mem_univ o⟩
  have hlow : ∀ i j, (μ * μ / U) ^ 2 ≤ (m i * m j / U) ^ 2 := fun i j ↦ by
    have := hi₀ i; have := hi₀ j; have := hm i
    gcongr
  refine ⟨(μ * μ / U) ^ 2, M * J / (μ * μ) + 1, by positivity, by positivity,
    fun i j hij ↦ (hlow i j).trans (gap_lower hm hinj hij).1, ?_⟩
  intro τ hτ y hy0 hy t ht
  have hid := identities_of_crossing h hτ hy0 hy
  have h00 : (0 : ℝ) ∈ Set.Ioo (-τ) τ := ⟨by linarith, hτ⟩
  have hp : ∀ t ∈ Set.Ioo (-τ) τ, dot m (y t).1 (y t).2.1 = J := fun t ht ↦ (hid t ht).product
  have e1 := rpotential_const isOpen_Ioo (convex_Ioo _ _) hy hp ht h00
  have e2 := spin_const isOpen_Ioo (convex_Ioo _ _) hy hp ht h00
  rw [hy0] at e1 e2
  refine ⟨hid t ht, e1, e2, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have := (gap_lower hm (gap_pos_of_ordered (hy t ht).2) hij).1
    rw [e1] at this
    exact (hlow i j).trans this
  · have := gap_upper hm (gap_pos_of_ordered (hy t ht).2) (hid t ht).centreZ (hid t ht).centreW hij
    rw [hp t ht] at this
    refine le_trans ?_ (lt_add_one _).le
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ this
    have hg := (gap_pos_of_ordered (hy t ht).2 i j hij).le
    have h1 : μ * μ ≤ m i * m j := by
      have := hi₀ i; have := hi₀ j; have := hm i; gcongr
    nlinarith

/-- From a perpendicular crossing the motion exists for all imaginary times, and all products of
gaps stay between two positive constants. -/
theorem global_imaginary_motion {k l : B} (hkl : k ≠ l) {o : B} {t₀ J : ℝ} {X β : B → ℝ}
    (h : Crossing m s q v a o t₀ J X β) :
    ∃ (δ Λ : ℝ) (y : ℝ → State B ℝ), 0 < δ ∧ 0 < Λ ∧ y 0 = start X β ∧
      ∀ t, (HasDerivAt y (rfield m (y t)) t ∧ y t ∈ ordered B) ∧
        Identities m o J (y t).1 (y t).2.1 ∧
        rpotential m (y t).1 (y t).2.1 = rpotential m X X ∧
        dot m (y t).1 (y t).2.2.2 = dot m X β ∧
        (∀ i j, i ≠ j → δ ≤ gap (y t).1 (y t).2.1 i j) ∧
        (∀ i j, i ≠ j → gap (y t).1 (y t).2.1 i j ≤ Λ) := by
  have hm := h.solution.positive
  obtain ⟨δ, Λ, hδ0, hΛ0, hXδ, facts⟩ := imag_bounds hkl h
  have hM0 : 0 < ∑ i, m i := sum_pos (fun i _ ↦ hm i) ⟨o, mem_univ o⟩
  set A := 1 + 2 * (∑ i, m i) * δ ^ (-(3 / 2) : ℝ) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨y, hy0, hy⟩ := exists_global_solution (y₀ := start X β) isOpen_ordered
    (contDiffOn_rfield m) fun T hT0 ↦ by
      set K : Set (State B ℝ) := {y | ‖y‖ ≤ ‖start X β‖ * Real.exp (A * T) ∧
        ∀ i j, i ≠ j → δ ≤ gap y.1 y.2.1 i j} with hK
      have hKc : IsCompact K := by
        refine (isCompact_closedBall (0 : State B ℝ)
          (‖start X β‖ * Real.exp (A * T))).of_isClosed_subset ?_ fun y hy ↦ by simpa using hy.1
        simp only [hK, Set.setOf_and, Set.setOf_forall]
        refine (isClosed_le continuous_norm continuous_const).inter
          (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
            isClosed_le continuous_const ?_)
        unfold gap; fun_prop
      have hKΩ : K ⊆ ordered B := fun y hy i j hij ↦ hδ0.trans_le (hy.2 i j hij)
      have hy0K : start X β ∈ K := by
        refine ⟨?_, hXδ⟩
        have : 1 ≤ Real.exp (A * T) := Real.one_le_exp (by positivity)
        nlinarith [norm_nonneg (start X β)]
      obtain ⟨y, hy0, hy⟩ := exists_solution_of_apriori hT0 isOpen_ordered (contDiffOn_rfield m) hKc
        hKΩ hy0K (fun τ hτ hτT y hy0 hy t ht ↦ by
          have hf := facts τ hτ y hy0 hy
          refine ⟨?_, (hf t ht).2.2.2.1⟩
          rw [← hy0]
          exact norm_le_exp hA0 hτT (fun r hr ↦ (hy r hr).1)
            (fun r hr ↦ norm_rfield_le hm hδ0 (hf r hr).2.2.2.1) t ht)
      exact ⟨y, hy0, fun t ht ↦ ⟨(hy t ht).1, hKΩ (hy t ht).2⟩⟩
  refine ⟨δ, Λ, y, hδ0, hΛ0, hy0, fun t ↦ ⟨hy t, ?_⟩⟩
  exact facts (|t| + 1) (by positivity) y hy0 (fun r _ ↦ hy r) t (abs_lt.1 (by linarith))

theorem equality_of_crossing {o k l : B} (hk : k ≠ o) (hl : l ≠ o) (hkl : k ≠ l)
    {t₀ J : ℝ} {X β : B → ℝ} (h : Crossing m s q v a o t₀ J X β) (hU : ∀ t ∈ s,
      Saari.inertia m (v t) = potential m (q t)) :
    angular m (q t₀) (v t₀) ^ 2 = Saari.inertia m (q t₀) * potential m (q t₀) := by
  have hm := h.solution.positive
  have hinj : ∀ i j, i ≠ j → 0 < gap X X i j := fun i j hij ↦ by
    refine mul_self_pos.2 (sub_ne_zero.2 fun e ↦ hij ?_)
    refine h.solution.regular t₀ h.mem ?_
    rw [h.position, h.position, e]
  set U := rpotential m X X with hUdef
  set H := dot m X β with hHdef
  have eU : potential m (q t₀) = U := by
    rw [potential, hUdef, rpotential]
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · subst hij; simp
    · rw [h.position, h.position, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, gap,
        Real.rpow_neg (mul_self_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_mul_self_eq_abs]
  have eH : angular m (q t₀) (v t₀) = H := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [h.position, h.velocity]; simp [Complex.inner, mul_comm]
  have eJ : Saari.inertia m (q t₀) = J := h.inertia t₀ h.mem
  have hle := angular_sq_le hm (q t₀) (v t₀)
  rw [hU t₀ h.mem] at hle
  rw [eH, eJ, eU] at hle ⊢
  by_contra hne
  have hC : 0 < J * U - H ^ 2 := sub_pos.2 (lt_of_le_of_ne hle hne)
  have hU0 : 0 < U := (gap_lower hm hinj hkl).2
  have hJ0 : 0 < J := by
    have hJ : 0 ≤ J := eJ ▸ inertia_nonneg hm _
    refine hJ.lt_of_ne fun e ↦ ?_
    rw [← e] at hC; nlinarith [sq_nonneg H]
  set M := ∑ i, m i with hM
  have hM0 : 0 < M := sum_pos (fun i _ ↦ hm i) ⟨o, mem_univ o⟩
  obtain ⟨δ, Λ, y, hδ0, hΛ0, hy0, hall⟩ := global_imaginary_motion hkl h
  -- an interval that is too long
  set b := M / ‖vec m (axis m o)‖ * (Λ / δ * ((√(m l))⁻¹ + (√(m k))⁻¹)) with hb
  set c := √((J * U - H ^ 2) / (M * Λ) ^ 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hb0 : 0 ≤ b := by positivity
  set T := (2 * b + c) / c + 1 with hT
  have hT0 : 0 < T := by positivity
  have hy' : ∀ t ∈ Set.Ioo (-T) T, HasDerivAt y (rfield m (y t)) t ∧ y t ∈ ordered B :=
    fun t _ ↦ (hall t).1
  have hf := fun t (_ : t ∈ Set.Ioo (-T) T) ↦ (hall t).2
  have hp : ∀ t ∈ Set.Ioo (-T) T, dot m (y t).1 (y t).2.1 = J := fun t ht ↦ (hf t ht).1.product
  have hvec : ∀ {Z : ℝ → B → ℝ} {P : B → ℝ} {t : ℝ}, (∀ i, HasDerivAt (fun r ↦ Z r i) (P i) t) →
      HasDerivAt (fun r ↦ vec m (Z r)) (vec m P) t := fun {Z P t} hZ ↦ by
    have h1 : HasDerivAt (fun r i ↦ √(m i) * Z r i) (fun i ↦ √(m i) * P i) t :=
      hasDerivAt_pi.2 fun i ↦ (hZ i).const_mul _
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : B ↦ ℝ).symm.toContinuousLinearMap.hasFDerivAt
      ).comp_hasDerivAt t h1
  have final := no_long_motion (Z := fun t ↦ vec m (y t).1) (W := fun t ↦ vec m (y t).2.1)
    (dZ := fun t ↦ vec m (y t).2.2.1) (dW := fun t ↦ vec m (y t).2.2.2) (E := axisVec m o)
    (J := J) (C := J * U - H ^ 2) (L := M * Λ) (b := b) (T := T) (inner_axisVec hm hk) hT0
    (fun t ht ↦ hvec (parts hy' ht).1) (fun t ht ↦ hvec (parts hy' ht).2.1)
    (fun t ht ↦ (height_le hm hk hl hkl hδ0 (hf t ht).1.centreZ (hf t ht).2.2.2.1
      (hf t ht).2.2.2.2).1)
    (fun t ht ↦ by
      obtain ⟨r, hr, e⟩ := shape_prop hm hk hkl (gap_pos_of_ordered (hy' t ht).2)
        (hf t ht).1.collinear hl
      refine ⟨r, hr, ?_⟩
      rw [perp_vec hm hk (hf t ht).1.centreZ, perp_vec hm hk (hf t ht).1.centreW, e]
      ext i; simp [vec]; ring)
    hJ0 (fun t ht ↦ by rw [inner_vec hm]; exact hp t ht) hC
    (fun t ht ↦ by
      simp only [inner_vec hm]
      have e1 := cross_zero isOpen_Ioo hy' hp ht
      have e2 := velocity_product isOpen_Ioo hy' hp ht
      rw [hp t ht, e2, (hf t ht).2.1]
      rw [(hf t ht).2.2.1] at e1 ⊢
      have : dot m (y t).2.2.1 (y t).2.1 = -H := by linarith
      rw [this]; ring)
    (fun t ht ↦ shape_product_le hm hk hkl (hf t ht).1.centreZ (hf t ht).1.centreW
      (gap_pos_of_ordered (hy' t ht).2) (hf t ht).2.2.2.2)
    (fun t ht ↦ (height_le hm hk hl hkl hδ0 (hf t ht).1.centreZ (hf t ht).2.2.2.1
      (hf t ht).2.2.2.2).2)
    (fun t ht ↦ (height_le hm hk hl hkl hδ0 (hf t ht).1.centreW
      (fun i j hij ↦ by rw [gap_symm]; exact (hf t ht).2.2.2.1 i j hij)
      (fun i j hij ↦ by rw [gap_symm]; exact (hf t ht).2.2.2.2 i j hij)).2)
  have : c * T = 2 * b + c + c := by rw [hT]; field_simp
  rw [← hc, this] at final; linarith

end Saari
