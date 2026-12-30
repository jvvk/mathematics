import LeanProofs.SortTime.Uniform
import LeanProofs.SortTime.Scale

/-! Uniform detection and the end of the rectangular argument. -/
namespace SortTime
open Real Filter

theorem detection_fifth :
    ∀ᶠ n : ℕ in atTop, ∀ m, Admissible m n →
      prob (fun M : Mat m n => ¬ Detect M (qSize n) (pSize n)) ≤ (m : ℝ) ^ (-(5 : ℝ)) := by
  filter_upwards [quarter_scale, log_scale 1 (by norm_num)] with n h hx
  intro m ha
  obtain ⟨hm, hscale⟩ := h m ha
  let t := (n : ℝ) ^ ((1 : ℝ) / 4)
  let R := 8 * (m : ℝ) ^ 2
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have : NeZero m := ⟨by omega⟩
  have ht : 16 ≤ t := by unfold t; nlinarith
  have he : t ^ 4 = n := root_four _ (by positivity)
  have hr : 576 * R ≤ t := by unfold R t; nlinarith
  have hR : 0 ≤ R := by unfold R; positivity
  have hq : qSize n ≤ m := Nat.floor_le_of_le (by linarith [ha.1, hx.1])
  obtain ⟨hw, h1, h2, h3⟩ := prefix_scale ht he (by linarith : R ≤ t)
  exact (uniform_failure hq hw R (pair_scale ht he hR hr) h1 h2 h3).trans (counting_cost hm)

theorem detection_rate : DetectionRate := by
  filter_upwards [detection_fifth, quarter_scale] with n hd hs
  intro m ha
  have hm := (hs m ha).1
  apply (hd m ha).trans
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m by omega)) (by norm_num)

end SortTime
