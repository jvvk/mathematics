import LeanProofs.SortTime.Sizes

/-! Assembly of the rectangular estimates, isolating the uniform detection event. -/
namespace SortTime
noncomputable section
open Real Filter

def DetectionRate : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m, Admissible m n →
    prob (fun M : Mat m n => ¬ Detect M (qSize n) (pSize n)) ≤ (m : ℝ) ^ (-(1 : ℝ) / 4)

theorem rates_of_detection (det : DetectionRate) : RectEstimates 1000000 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 m_large
  filter_upwards [det, log_scale 8192 (by norm_num),
    (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).eventually
        (eventually_ge_atTop ((K : ℝ) + 32))))] with n hd hs hx
  intro m ha
  have hK' : K ≤ m := by exact_mod_cast (show (K : ℝ) ≤ m by linarith [ha.1])
  obtain ⟨hm, hy, hbig, ht⟩ := hK m hK'
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm2 : 2 * m ≤ n := by
    exact_mod_cast (by linarith [ha.2, hs.2] : 2 * (m : ℝ) ≤ n)
  let y := logb 2 m
  have hy0 : 0 ≤ y := by unfold y; linarith
  let h := ⌈12 * y⌉₊
  let l := ⌈64 * y⌉₊
  let z := ⌊512 * y⌋₊
  have hh1 : 12 * y ≤ h := Nat.le_ceil _
  have hh2 : (h : ℝ) < 12 * y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl1 : 64 * y ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) < 64 * y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hz1 : (z : ℝ) ≤ 512 * y := Nat.floor_le (by positivity)
  have hz2 : 512 * y < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  change 2 ≤ y at hy
  change 524288 * y ≤ m at hbig
  have hh : h ≤ m := by exact_mod_cast (by linarith : (h : ℝ) ≤ m)
  have hh' : 15 ≤ h := by exact_mod_cast (by linarith : (15 : ℝ) ≤ h)
  have hz : z ≤ m := by exact_mod_cast (by linarith : (z : ℝ) ≤ m)
  let N := n - h
  have hn : n = h + N := by unfold N; omega
  have hmn : m ≤ N := by omega
  have hmn' : (m : ℝ) ≤ N := by exact_mod_cast hmn
  obtain ⟨r, hr, hr1, hr2⟩ := choose_power N (128 * y) (by linarith) (by linarith)
  obtain ⟨hq, hr3, hr4⟩ := r_bounds ha hn (by omega) (by linarith) hy hbig hr (by
    change _ ≤ 256 * y; linarith)
  have hr5 : 2 * r ≤ m := by exact_mod_cast (by linarith [ha.1, hs.1] : 2 * (r : ℝ) ≤ m)
  obtain ⟨L, hL, hL1, hL2, hL3, hL4⟩ := interval_sizes hm ht hy
  have hhn : h ≤ n := by omega
  have had : ∀ x b, L ≤ x → x ≤ m → l ≤ b → b ≤ z → Admissible b x := by
    intro x b hlx hxm hlb hbz
    exact child_dims hm1 hxm (hL1.trans (Nat.pow_le_pow_left hlx _))
      (hl1.trans (by exact_mod_cast hlb)) ((by exact_mod_cast hbz : (b : ℝ) ≤ z).trans hz1)
  have hb : basicCost N m r h l z ≤ 6 * (m : ℝ) ^ (-(5 : ℝ)) := by
    apply basic_cost_bound hm1
    all_goals unfold y at *; linarith
  have hd' := hd m ha
  have : NeZero m := ⟨by omega⟩
  refine ⟨h, r, qSize n, pSize n, z, hhn, childSize r, hq, by omega,?_,?_,?_⟩
  · change _ ≤ 600 * y; linarith
  · exact (basic_failure hhn hn (by omega : r < m)
      (fun b => had (m - r) b (by omega) (by omega))).trans
      (hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  · exact (extra_failure hhn hh' hn (by omega) (by omega) hL hL1 had
      (width_room hm ha hr4) hd').trans (extra_cost_bound hm1 hbig hr3 hh hz hL2 hL3 hb)

theorem mean_abs_dev_of_detection (det : DetectionRate) :
    ∃ C : ℝ, ∀ n : ℕ,
      (∑ A : Mat n n, |(T A : ℝ) - 2 * logStar n|) / 2 ^ (n * n) ≤ C :=
  mean_abs_dev_of_estimates (by norm_num) (rates_of_detection det)

end
end SortTime
