import LeanProofs.NgonHalfDisc.Law
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The exact single-slice integration of section 2. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Ngon
variable {m : ℕ}

theorem continuous_score : Continuous (score (m := m)) := by
  unfold score slack; fun_prop

theorem density_real (m : ℕ) : (density m).toReal = m.factorial / (turn ^ m) := by
  simp [density, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal turn_pos.le]

def win (m : ℕ) : Set (Vec m) := {x | π < score x} ∩ simplex m
theorem measurable_win : MeasurableSet (win m) :=
  (measurableSet_lt measurable_const continuous_score.measurable).inter measurable_simplex

theorem success_ae :
    {θ : Vec (m + 1) | π / 2 < area θ} =ᵐ[iid (m + 1)] gaps ⁻¹' {x | π < score x} := by
  filter_upwards [ae_cube] with θ h
  change π / 2 < area θ ↔ π < score (gaps θ)
  rw [area_gaps h]; unfold score slack; constructor <;> intro <;> linarith

theorem simplex_probability (m : ℕ) :
    p (m + 1) = m.factorial / turn ^ m * (volume (win m)).toReal := by
  rw [p, measure_congr success_ae, gap_law (measurableSet_lt measurable_const
    continuous_score.measurable), ENNReal.toReal_mul, density_real]
  rfl

def clamp (z : ℝ) := max (-1) (min 1 z)
def arc (t B : ℝ) := min t (2 * arccos (clamp ((π - B) / (2 * sin (t / 2)))))
def width (x : Vec m) := if slack x = turn then 0 else arc (slack x) (∑ i, sin (x i))

theorem acos_test {v : ℝ} (hv : |v| < π) (z : ℝ) :
    z < cos v ↔ |v| < arccos (clamp z) := by
  rw [← cos_abs]
  rcases le_or_gt z (-1) with h|h
  · rw [show clamp z = -1 by
          rw [clamp, min_eq_right (show z ≤ 1 by linarith), max_eq_left h],
      arccos_eq_pi.mpr le_rfl]
    have hl := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg v) le_rfl hv
    rw [cos_pi] at hl
    exact iff_of_true (h.trans_lt hl) hv
  rcases le_or_gt 1 z with k|k
  · rw [show clamp z = 1 by unfold clamp; rw [min_eq_left k]; norm_num,
      arccos_eq_zero.mpr le_rfl]
    exact iff_of_false (not_lt.mpr ((cos_le_one _).trans k)) (not_lt.mpr (abs_nonneg _))
  rw [show clamp z = z by unfold clamp; rw [min_eq_right k.le, max_eq_right h.le]]
  have eq := strictAntiOn_cos.lt_iff_gt
    (show arccos z ∈ Icc 0 π from ⟨arccos_nonneg _, arccos_le_pi _⟩)
    (show |v| ∈ Icc 0 π from ⟨abs_nonneg _,hv.le⟩)
  rw [cos_arccos h.le k.le] at eq
  exact eq

theorem last_pair (t u : ℝ) :
    sin u + sin (t - u) = 2 * sin (t / 2) * cos (u - t / 2) := by
  rw [sin_add_sin, show (u + (t - u)) / 2 = t / 2 by ring,
    show (u - (t - u)) / 2 = u - t / 2 by ring]

theorem slice_length {t : ℝ} (ht : 0 < t) (ht' : t < turn) (B : ℝ) :
    volume {u : ℝ | u ∈ Ico 0 t ∧ π < B + (sin u + sin (t - u))} =
      ENNReal.ofReal (arc t B) := by
  let z := (π - B) / (2 * sin (t/2))
  let a := arccos (clamp z)
  have hπ : t / 2 < π := by unfold turn at ht'; linarith
  have hc : 0 < 2 * sin (t/2) := mul_pos (by norm_num)
    (sin_pos_of_pos_of_lt_pi (by linarith) hπ)
  have he : {u : ℝ | u ∈ Ico 0 t ∧ π < B + (sin u + sin (t - u))} =ᵐ[volume]
      Ioo (t/2 - min (t/2) a) (t/2 + min (t/2) a) := by
    filter_upwards [Ioo_ae_eq_Ico (a := (0:ℝ)) (b := t) (μ := volume)] with u hu
    rw [← show u ∈ Ioo 0 t ↔ u ∈ Ico 0 t from hu, last_pair,
      ← sub_lt_iff_lt_add', mul_comm (2 * sin (t / 2)), ← div_lt_iff₀ hc,
      show (π - B) / (2 * sin (t / 2)) = z from rfl]
    have mem (r : ℝ) : u ∈ Ioo (t/2 - r) (t/2 + r) ↔ |u - t/2| < r := by
      rw [mem_Ioo, abs_lt]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    have mem' : u ∈ Ioo 0 t ↔ |u - t/2| < t/2 := by
      simpa [add_halves] using mem (t/2)
    rw [mem', mem, lt_min_iff]
    exact and_congr_right fun h => acos_test (h.trans hπ) z
  rw [measure_congr he, Real.volume_Ioo]
  change ENNReal.ofReal _ = ENNReal.ofReal (min t (2*a))
  congr 1
  rcases le_total (t/2) a with h|h
  · rw [min_eq_left h, min_eq_left (show t ≤ 2*a by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (show 2*a ≤ t by linarith)]; ring

def join (u : ℝ) (x : Vec m) : Vec (m + 1) := Fin.cons u x

theorem win_join (u : ℝ) (x : Vec m) :
    join u x ∈ win (m + 1) ↔ x ∈ simplex m ∧ u ∈ Ico 0 (slack x) ∧
      π < (∑ i, sin (x i)) + (sin u + sin (slack x - u)) := by
  simp only [win, mem_inter_iff, mem_ofPred_eq, score, simplex, slack, Fin.sum_univ_succ,
    Fin.forall_fin_succ, join, Fin.cons_zero, Fin.cons_succ, mem_Ico]
  rw [show turn - (u + ∑ i, x i) = turn - ∑ i, x i - u by ring]
  constructor
  · rintro ⟨h, ⟨hu,hx⟩, ht⟩
    exact ⟨⟨hx,by linarith⟩,⟨hu,by linarith⟩,by linarith⟩
  · rintro ⟨⟨hx,_⟩,⟨hu,ht⟩,h⟩
    exact ⟨by linarith, ⟨hu,hx⟩, by linarith⟩

theorem fiber (x : Vec m) :
    volume {u | join u x ∈ win (m + 1)} =
    (simplex m).indicator (fun y => ENNReal.ofReal (width y)) x := by
  simp_rw [win_join]
  by_cases h : x ∈ simplex m
  · simp only [h, true_and, indicator_of_mem, width]
    have hp : 0 < slack x := sub_pos.mpr h.2
    have ht : slack x ≤ turn := sub_le_self _ (Finset.sum_nonneg fun i _ => h.1 i)
    split
    next he =>
      have hz : ∑ i, x i = 0 := by unfold slack at he; linarith
      have hx (i : Fin m) : x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h.1 i)).mp hz i (Finset.mem_univ _)
      simp [he, hx, turn, sin_two_pi_sub, pi_pos.not_gt]
    next he => exact slice_length hp (lt_of_le_of_ne ht he) _
  · simp [h]

theorem join_law : MeasurePreserving (fun z : ℝ × Vec m => join z.1 z.2)
    (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm _
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero, cast_eq, join] using! h

theorem volume_win (m : ℕ) :
    (volume (win (m + 1))).toReal = ∫ x in simplex m, width x := by
  rw [← join_law.measure_preimage measurable_win.nullMeasurableSet,
    Measure.prod_apply_symm (measurable_win.preimage join_law.measurable)]
  have hm : Measurable (width (m := m)) := by
    unfold width slack arc clamp
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const (by fun_prop)
  have hn : 0 ≤ᵐ[volume.restrict (simplex m)] width := by
    filter_upwards [ae_restrict_mem measurable_simplex] with x hx
    change 0 ≤ width x
    unfold width arc; split
    · exact le_rfl
    · exact le_min (sub_nonneg.mpr hx.2.le) (mul_nonneg (by norm_num) (arccos_nonneg _))
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
    ← lintegral_indicator measurable_simplex]
  exact congrArg ENNReal.toReal (lintegral_congr (fun x => fiber x))

/-- Section 2 with n = k+2. This also works for the two and three point cases. -/
theorem finite_integral (k : ℕ) :
    p (k + 2) = (k + 1).factorial / (2 * π) ^ (k + 1) * ∫ x in simplex k, width x := by
  rw [simplex_probability, volume_win]; rfl
end Ngon
