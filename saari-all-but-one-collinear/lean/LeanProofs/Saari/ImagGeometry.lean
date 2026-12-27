import LeanProofs.Saari.ImagIdentities
import LeanProofs.Saari.LongTime
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shape bounds in imaginary time

Two centred lists in the same strict order whose gap products lie between `δ` and `Λ`, and whose
nonexceptional entries are proportional up to translation. Their projections off the axis `E` of the
exceptional label are positively proportional, and the heights over `E` are controlled.
-/

open Finset
open scoped RealInnerProductSpace

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ}

/-- A list as a vector whose Euclidean product is the mass product. -/
noncomputable def vec (m X : B → ℝ) : EuclideanSpace ℝ B := WithLp.toLp 2 fun i ↦ √(m i) * X i

omit [DecidableEq B] in
lemma inner_vec (hm : ∀ i, 0 < m i) (X Y : B → ℝ) : ⟪vec m X, vec m Y⟫ = dot m X Y := by
  simp only [vec, PiLp.inner_apply, dot]
  refine sum_congr rfl fun i _ ↦ ?_
  have := Real.mul_self_sqrt (hm i).le
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination (X i * Y i) * this

/-- The mass of the nonexceptional labels. -/
def restMass (m : B → ℝ) (o : B) : ℝ := ∑ i ∈ univ.erase o, m i

/-- The mean of the nonexceptional entries. -/
noncomputable def restMean (m : B → ℝ) (o : B) (Z : B → ℝ) : ℝ :=
  (∑ i ∈ univ.erase o, m i * Z i) / restMass m o

/-- The direction of the exceptional label in the centred space. -/
noncomputable def axis (m : B → ℝ) (o i : B) : ℝ := if i = o then -(restMass m o / m o) else 1

/-- The nonexceptional entries centred among themselves, zero at the exceptional label. -/
noncomputable def shape (m : B → ℝ) (o : B) (Z : B → ℝ) (i : B) : ℝ :=
  if i = o then 0 else Z i - restMean m o Z

/-- The unit vector along the axis. -/
noncomputable def axisVec (m : B → ℝ) (o : B) : EuclideanSpace ℝ B :=
  ‖vec m (axis m o)‖⁻¹ • vec m (axis m o)

lemma sum_split (o : B) (f : B → ℝ) : ∑ i, f i = f o + ∑ i ∈ univ.erase o, f i :=
  (add_sum_erase univ f (mem_univ o)).symm

section Static

variable (hm : ∀ i, 0 < m i) {o k l : B} (hk : k ≠ o) (hl : l ≠ o) (hkl : k ≠ l)
include hm hk

lemma restMass_pos : 0 < restMass m o :=
  sum_pos (fun i _ ↦ hm i) ⟨k, mem_erase.2 ⟨hk, mem_univ k⟩⟩

lemma norm_axis_pos : 0 < ‖vec m (axis m o)‖ := by
  refine norm_pos_iff.2 fun h ↦ ?_
  have := congrArg (fun x : EuclideanSpace ℝ B ↦ x k) h
  simp only [vec, axis, hk, if_false, mul_one, PiLp.zero_apply] at this
  exact (Real.sqrt_pos.2 (hm k)).ne' this

lemma inner_axisVec : ⟪axisVec m o, axisVec m o⟫ = 1 := by
  have := norm_axis_pos hm hk
  rw [axisVec, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  field_simp

lemma dot_axis {Z : B → ℝ} (hZ : ∑ i, m i * Z i = 0) :
    dot m Z (axis m o) = restMean m o Z * ((∑ i, m i) * restMass m o / m o) ∧
      m o * Z o = -(restMean m o Z * restMass m o) := by
  have h1 := restMass_pos hm hk
  have ho := hm o
  have e1 : ∑ i ∈ univ.erase o, m i * Z i = restMean m o Z * restMass m o := by
    rw [restMean]; field_simp
  have e2 : m o * Z o = -(restMean m o Z * restMass m o) := by
    rw [sum_split o, e1] at hZ; linarith
  refine ⟨?_, e2⟩
  rw [dot, sum_split o]
  have e3 : ∑ i ∈ univ.erase o, m i * (Z i * axis m o i) = restMean m o Z * restMass m o := by
    rw [← e1]
    exact sum_congr rfl fun i hi ↦ by simp [axis, (mem_erase.1 hi).1]
  have e4 : ∑ i, m i = m o + restMass m o := sum_split o m
  rw [e3, e4]
  simp only [axis, if_true]
  have : m o * (Z o * -(restMass m o / m o)) = -(m o * Z o) * (restMass m o / m o) := by ring
  rw [this, e2]; field_simp; ring

lemma axis_sq : ‖vec m (axis m o)‖ ^ 2 = (∑ i, m i) * restMass m o / m o := by
  have ho := hm o
  rw [← real_inner_self_eq_norm_sq, inner_vec hm, dot, sum_split o]
  have e3 : ∑ i ∈ univ.erase o, m i * (axis m o i * axis m o i) = restMass m o :=
    sum_congr rfl fun i hi ↦ by simp [axis, (mem_erase.1 hi).1]
  have e4 : ∑ i, m i = m o + restMass m o := sum_split o m
  rw [e3, e4]; simp only [axis, if_true]; field_simp; ring

lemma perp_vec {Z : B → ℝ} (hZ : ∑ i, m i * Z i = 0) :
    perp (axisVec m o) (vec m Z) = vec m (shape m o Z) := by
  have hn := norm_axis_pos hm hk
  obtain ⟨h1, h2⟩ := dot_axis hm hk hZ
  have hr := restMass_pos hm hk
  have e : ⟪vec m Z, axisVec m o⟫ • axisVec m o = restMean m o Z • vec m (axis m o) := by
    rw [axisVec, inner_smul_right, inner_vec hm, h1, ← axis_sq hm hk, smul_smul]
    congr 1; field_simp
  rw [perp, e]
  ext i
  simp only [vec, shape, axis, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with hi
  · subst hi
    have ho := hm i
    have : Z i = -(restMean m i Z * restMass m i / m i) := by field_simp; linarith
    rw [this]; ring
  · ring

lemma inner_axisVec_eq {Z : B → ℝ} (hZ : ∑ i, m i * Z i = 0) :
    ⟪vec m Z, axisVec m o⟫ = -((∑ i, m i) / ‖vec m (axis m o)‖) * Z o := by
  obtain ⟨h1, h2⟩ := dot_axis hm hk hZ
  have ho := hm o
  rw [axisVec, inner_smul_right, inner_vec hm, h1]
  have : Z o = -(restMean m o Z * restMass m o / m o) := by field_simp; linarith
  rw [this]; ring

omit hm hk [DecidableEq B] in
/-- The largest gap occurs at the same pair in both lists. -/
lemma extremes [Nonempty B] {Z W : B → ℝ} (h : ∀ i j, i ≠ j → 0 < gap Z W i j) :
    ∃ a c, (∀ i j, |Z j - Z i| ≤ Z a - Z c) ∧ ∀ i j, |W j - W i| ≤ W a - W c := by
  classical
  obtain ⟨a, ha⟩ := Finite.exists_max Z
  obtain ⟨c, hc⟩ := Finite.exists_min Z
  have ha' : ∀ i, W i ≤ W a := fun i ↦ by
    rcases eq_or_ne i a with rfl | hi
    · exact le_rfl
    have h1 := h i a hi; have h2 := ha i
    unfold gap at h1; by_contra h3; push Not at h3
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3.le)]
  have hc' : ∀ i, W c ≤ W i := fun i ↦ by
    rcases eq_or_ne c i with rfl | hi
    · exact le_rfl
    have h1 := h c i hi; have h2 := hc i
    unfold gap at h1; by_contra h3; push Not at h3
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3.le)]
  exact ⟨a, c, fun i j ↦ abs_sub_le_iff.2 ⟨by linarith [ha j, hc i], by linarith [ha i, hc j]⟩,
    fun i j ↦ abs_sub_le_iff.2 ⟨by linarith [ha' j, hc' i], by linarith [ha' i, hc' j]⟩⟩

/-- An entry of the shape is at most the largest gap. -/
lemma shape_le {Z : B → ℝ} {D : ℝ} (hD : ∀ i j, |Z j - Z i| ≤ D) (i : B) :
    |shape m o Z i| ≤ D := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD i i)
  have hr := restMass_pos hm hk
  unfold shape
  split_ifs with hi
  · simpa using hD0
  have e : Z i - restMean m o Z = (∑ j ∈ univ.erase o, m j * (Z i - Z j)) / restMass m o := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, restMean]
    rw [show ∑ i ∈ univ.erase o, m i = restMass m o from rfl]; field_simp
  rw [e, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  calc _ ≤ ∑ j ∈ univ.erase o, |m j * (Z i - Z j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ univ.erase o, m j * D := sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_pos (hm j)]; exact mul_le_mul_of_nonneg_left (hD j i) (hm j).le
    _ = D * restMass m o := by rw [← sum_mul, mul_comm]; rfl

omit hk in
lemma entry_le {Z : B → ℝ} (hZ : ∑ i, m i * Z i = 0) {D : ℝ} (hD : ∀ i j, |Z j - Z i| ≤ D) (i : B) :
    |Z i| ≤ D := by
  have hM : 0 < ∑ j, m j := sum_pos (fun i _ ↦ hm i) ⟨i, mem_univ i⟩
  have e : (∑ j, m j) * Z i = ∑ j, m j * (Z i - Z j) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hZ, sub_zero]
  have : (∑ j, m j) * |Z i| ≤ (∑ j, m j) * D := by
    rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM, e, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_pos (hm j)]; exact mul_le_mul_of_nonneg_left (hD j i) (hm j).le
  exact le_of_mul_le_mul_left this hM

include hl hkl

omit hl in
/-- Proportionality of the shapes. -/
lemma shape_prop {Z W : B → ℝ} (h : ∀ i j, i ≠ j → 0 < gap Z W i j)
    (hcol : ∀ i j n, i ≠ o → j ≠ o → n ≠ o → (Z j - Z i) * (W n - W i) = (Z n - Z i) * (W j - W i))
    (hl : l ≠ o) :
    ∃ r : ℝ, 0 < r ∧ shape m o W = r • shape m o Z := by
  have hg := h k l hkl
  unfold gap at hg
  have hz : Z l - Z k ≠ 0 := fun e ↦ by rw [e] at hg; simp at hg
  have hr := restMass_pos hm hk
  set r := (W l - W k) / (Z l - Z k) with hrdef
  have hr0 : 0 < r := by
    rcases lt_or_gt_of_ne hz with hz' | hz'
    · exact div_pos_of_neg_of_neg (by nlinarith) hz'
    · exact div_pos (by nlinarith) hz'
  have hW : ∀ i, i ≠ o → W i = W k + r * (Z i - Z k) := fun i hi ↦ by
    have := hcol k l i hk hl hi
    rw [hrdef]; field_simp; linarith
  have hmean : restMean m o W = W k + r * (restMean m o Z - Z k) := by
    have : ∑ i ∈ univ.erase o, m i * W i
        = restMass m o * (W k - r * Z k) + r * ∑ i ∈ univ.erase o, m i * Z i := by
      rw [restMass, sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i hi ↦ by rw [hW i (mem_erase.1 hi).1]; ring
    rw [restMean, this, restMean]; field_simp; ring
  refine ⟨r, hr0, funext fun i ↦ ?_⟩
  simp only [shape, Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · simp
  · rw [hW i hi, hmean]; ring

/-- The height over the axis is controlled by the shape. -/
lemma height_le {Z W : B → ℝ} {δ Λ : ℝ} (hδ : 0 < δ) (hZ : ∑ i, m i * Z i = 0)
    (h1 : ∀ i j, i ≠ j → δ ≤ gap Z W i j) (h2 : ∀ i j, i ≠ j → gap Z W i j ≤ Λ) :
    perp (axisVec m o) (vec m Z) ≠ 0 ∧ |⟪vec m Z, axisVec m o⟫| ≤
      ((∑ i, m i) / ‖vec m (axis m o)‖ * (Λ / δ * ((√(m l))⁻¹ + (√(m k))⁻¹)))
        * ‖perp (axisVec m o) (vec m Z)‖ := by
  have hpos : ∀ i j, i ≠ j → 0 < gap Z W i j := fun i j hij ↦ hδ.trans_le (h1 i j hij)
  haveI : Nonempty B := ⟨o⟩
  obtain ⟨a, c, hZD, hWD⟩ := extremes hpos
  have hn := norm_axis_pos hm hk
  have hM : 0 < ∑ j, m j := sum_pos (fun i _ ↦ hm i) ⟨o, mem_univ o⟩
  have hgkl := h1 k l hkl
  have habs : δ ≤ |Z l - Z k| * |W l - W k| := by
    rw [← abs_mul]; exact hgkl.trans (le_abs_self _)
  have hZkl : 0 < |Z l - Z k| := by
    refine (abs_nonneg _).lt_of_ne fun e ↦ ?_
    rw [← e, zero_mul] at habs; linarith
  have hWkl : 0 < |W l - W k| := by
    refine (abs_nonneg _).lt_of_ne fun e ↦ ?_
    rw [← e, mul_zero] at habs; linarith
  have hca : c ≠ a := by
    rintro rfl; have := hZD k l; rw [sub_self] at this; linarith
  have hD : (Z a - Z c) ≤ Λ / δ * |Z l - Z k| := by
    have hΛ := h2 c a hca
    unfold gap at hΛ
    have hDpos : 0 < Z a - Z c := hZkl.trans_le (hZD k l)
    have hW := hWD k l
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    calc (Z a - Z c) * δ ≤ (Z a - Z c) * (|Z l - Z k| * |W l - W k|) := by gcongr
      _ ≤ (Z a - Z c) * (|Z l - Z k| * (W a - W c)) := by gcongr
      _ = ((Z a - Z c) * (W a - W c)) * |Z l - Z k| := by ring
      _ ≤ Λ * |Z l - Z k| := by gcongr
  rw [perp_vec hm hk hZ, inner_axisVec_eq hm hk hZ]
  have hcomp : ∀ i, |shape m o Z i| ≤ (√(m i))⁻¹ * ‖vec m (shape m o Z)‖ := fun i ↦ by
    have hs := Real.sqrt_pos.2 (hm i)
    have := PiLp.norm_apply_le (vec m (shape m o Z)) i
    simp only [vec, norm_mul, Real.norm_eq_abs, abs_of_pos hs] at this
    rw [inv_mul_eq_div, le_div_iff₀ hs, mul_comm]; exact this
  have hdiff : |Z l - Z k| ≤ ((√(m l))⁻¹ + (√(m k))⁻¹) * ‖vec m (shape m o Z)‖ := by
    have e : Z l - Z k = shape m o Z l - shape m o Z k := by simp [shape, hk, hl]
    rw [e, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hcomp l) (hcomp k))
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [h0, norm_zero, mul_zero] at hdiff; linarith
  have hΛ0 : 0 ≤ Λ / δ := div_nonneg (hδ.le.trans (hgkl.trans (h2 k l hkl))) hδ.le
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (∑ i, m i) / ‖vec m (axis m o)‖), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |Z o| ≤ Z a - Z c := entry_le hm hZ hZD o
    _ ≤ _ := hD
    _ ≤ Λ / δ * (((√(m l))⁻¹ + (√(m k))⁻¹) * ‖vec m (shape m o Z)‖) := by gcongr
    _ = _ := by ring

omit hl in
/-- The product of the shapes is bounded. -/
lemma shape_product_le {Z W : B → ℝ} {Λ : ℝ} (hZ : ∑ i, m i * Z i = 0) (hW : ∑ i, m i * W i = 0)
    (h1 : ∀ i j, i ≠ j → 0 < gap Z W i j) (h2 : ∀ i j, i ≠ j → gap Z W i j ≤ Λ) :
    ⟪perp (axisVec m o) (vec m Z), perp (axisVec m o) (vec m W)⟫ ≤ (∑ i, m i) * Λ := by
  haveI : Nonempty B := ⟨o⟩
  obtain ⟨a, c, hZD, hWD⟩ := extremes h1
  have hca : c ≠ a := by
    rintro rfl
    have := hZD k l; rw [sub_self] at this
    have h3 := h1 k l hkl
    unfold gap at h3
    rw [abs_nonpos_iff.1 this] at h3; simp at h3
  rw [perp_vec hm hk hZ, perp_vec hm hk hW, inner_vec hm, dot, sum_mul]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hm i).le
  have b1 := shape_le hm hk hZD i
  have b2 := shape_le hm hk hWD i
  calc _ ≤ |shape m o Z i| * |shape m o W i| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (Z a - Z c) * (W a - W c) := mul_le_mul b1 b2 (abs_nonneg _) ((abs_nonneg _).trans b1)
    _ ≤ Λ := h2 c a hca

end Static

/-- Upper bound for the gap products from the constant mass product. -/
lemma gap_upper {Z W : B → ℝ} (hm : ∀ i, 0 < m i) (h : ∀ i j, i ≠ j → 0 < gap Z W i j)
    (hZ : ∑ i, m i * Z i = 0) (hW : ∑ i, m i * W i = 0) {i j : B} (hij : i ≠ j) :
    m i * m j * gap Z W i j ≤ (∑ i, m i) * dot m Z W := by
  have hnn : ∀ i j, 0 ≤ m i * m j * gap Z W i j := fun i j ↦ by
    rcases eq_or_ne i j with rfl | e
    · simp [gap]
    · have := h i j e; have := hm i; have := hm j; positivity
  have key : ∑ i, ∑ j, m i * m j * gap Z W i j = 2 * ((∑ i, m i) * dot m Z W) := by
    have e : ∀ i, ∑ j, m i * m j * gap Z W i j
        = m i * dot m Z W + m i * (Z i * W i) * ∑ j, m j := fun i ↦ by
      have : ∑ j, m i * m j * gap Z W i j = m i * ∑ j, m j * (Z j * W j)
          - m i * W i * ∑ j, m j * Z j - m i * Z i * ∑ j, m j * W j
          + m i * (Z i * W i) * ∑ j, m j := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by unfold gap; ring
      rw [this, hZ, hW]; simp [dot]
    simp only [e, sum_add_distrib, ← sum_mul]
    rw [show ∑ i, m i * (Z i * W i) = dot m Z W from rfl]; ring
  have hsum : m i * m j * gap Z W i j + m j * m i * gap Z W j i
      ≤ ∑ i, ∑ j, m i * m j * gap Z W i j := by
    have h1 := single_le_sum (fun l _ ↦ hnn i l) (mem_univ j)
    have h2 := single_le_sum (fun l _ ↦ hnn j l) (mem_univ i)
    have h3 : ∑ k ∈ ({i, j} : Finset B), ∑ l, m k * m l * gap Z W k l
        ≤ ∑ k, ∑ l, m k * m l * gap Z W k l :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ sum_nonneg fun l _ ↦ hnn k l
    rw [sum_pair hij] at h3; linarith
  have : gap Z W j i = gap Z W i j := by unfold gap; ring
  rw [this, key] at hsum; linarith

end Saari
