import LeanProofs.SortTime.Budget
import LeanProofs.SortTime.ExtraCost

/-! A single parameter choice for both rectangular failure rates. -/
namespace SortTime
noncomputable section
open Real Filter
variable {m n r h l z L N : ℕ}

theorem root_four (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

theorem sm_width (hm : 32768 ^ 4 ≤ m) {x : ℕ} (hx : x ≤ m) :
    32768 * width x ≤ m := by
  have h1 : width x ^ 4 ≤ x ^ 3 := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have h2 : (32768 * width x) ^ 4 ≤ m ^ 4 := by
    rw [mul_pow, pow_succ m 3, mul_comm (m ^ 3)]
    exact Nat.mul_le_mul hm (h1.trans (Nat.pow_le_pow_left hx _))
  exact le_of_not_gt fun h => h2.not_gt (Nat.pow_lt_pow_left h (by decide))

theorem child_dims (hm : 1 ≤ (m : ℝ)) {x b : ℕ} (hx : x ≤ m) (hp : m ≤ x ^ 4)
    (hl : 64 * logb 2 m ≤ b) (hz : (b : ℝ) ≤ 512 * logb 2 m) : Admissible b x := by
  have hx' : 0 < x := by
    by_contra! h
    have he : x = 0 := by omega
    simp [he] at hp
    norm_num [hp] at hm
  have h1 : logb 2 x ≤ logb 2 m :=
    logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hx)
  have h2 : logb 2 m ≤ 4 * logb 2 x := by
    have he := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < (m : ℝ))
      (by exact_mod_cast hp : (m : ℝ) ≤ (x : ℝ) ^ 4)
    rw [logb_pow] at he; norm_num at he; exact he
  exact ⟨by linarith, by linarith [logb_nonneg (by norm_num : (1 : ℝ)<2) hm]⟩

def qSize (n : ℕ) := ⌊logb 2 n / 2⌋₊
def pSize (n : ℕ) := ⌊5 * logb 2 n / 4⌋₊

theorem r_bounds (ha : Admissible m n) (hn : n = h + N) (hh : h ≤ N)
    (hx : 32 ≤ logb 2 n) (hy : 2 ≤ logb 2 m) (hs : 524288 * logb 2 m ≤ m)
    (hl : r ≤ Nat.log 2 N) (hu : N * (1 / 2 : ℝ) ^ r ≤ 256 * logb 2 m) :
    qSize n ≤ r ∧ (m : ℝ) ≤ 8192 * r ∧ (r : ℝ) ≤ logb 2 n := by
  have hn' : 0 < (n : ℝ) := by
    by_contra! h
    have : n = 0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg n))
    norm_num [this] at hx
  have h1 : (n : ℝ) ≤ 2 * N := by exact_mod_cast (show n ≤ 2 * N by omega)
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ 9 * m * 2 ^ r := by
    rw [one_div, inv_pow,← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hu
    have h3 : 256 * logb 2 m ≤ 256 * (m : ℝ) := by linarith
    linarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 ^ r)]
  have hm : 0 < (m : ℝ) := by linarith
  have h3 := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn' h2
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) hm.ne',
    logb_pow, logb_pow, logb_self_eq_one (by norm_num)] at h3
  push_cast at h3
  have hb : logb 2 n / 2 ≤ r := by linarith [ha.2]
  have hr : (r : ℝ) ≤ logb 2 n := by
    have h : r ≤ Nat.log 2 n := hl.trans (Nat.log_mono_right (by omega))
    exact le_trans (Nat.cast_le.mpr h) (by simpa using natLog_le_logb n 2)
  exact ⟨Nat.floor_le_of_le hb, by linarith [ha.2], hr⟩

theorem interval_sizes (hm : 32768 ^ 4 ≤ m) (ht : 8 * logb 2 m ≤ (m : ℝ) ^ ((1 : ℝ) / 4))
    (hy : 2 ≤ logb 2 m) :
    ∃ L : ℕ, 0 < L ∧ m ≤ L ^ 4 ∧ 8 * logb 2 m ≤ L ∧
      (L : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 4) ∧ 2 * L ≤ m := by
  let t := (m : ℝ) ^ ((1 : ℝ) / 4)
  let L := ⌈t⌉₊
  have ht1 : 16 ≤ t := by unfold t; linarith
  have ht0 : 0 ≤ t := by linarith
  have he : t ^ 4 = m := root_four _ (by positivity)
  have h1 : t ≤ L := Nat.le_ceil _
  have h2 : (L : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  have h3 : (m : ℝ) ≤ (L : ℝ) ^ 4 := he.ge.trans (pow_le_pow_left₀ ht0 h1 4)
  have h4 : 2 * (L : ℝ) ≤ m := by
    have h5 := pow_le_pow_right₀ (show 1 ≤ t by linarith) (by decide : 2 ≤ (4 : ℕ))
    nlinarith
  refine ⟨L,?_, by exact_mod_cast h3, ht.trans h1, by change (L : ℝ) ≤ 2 * t; linarith,
    by exact_mod_cast h4⟩
  exact_mod_cast (by linarith : (0 : ℝ) < L)

theorem width_room (hm : 32768 ^ 4 ≤ m) (ha : Admissible m n)
    (hr : (r : ℝ) ≤ logb 2 n) (x : ℕ) (hx : x ≤ m) :
    r + width x ≤ pSize n := by
  have he : (32768 : ℝ) * width x ≤ m := by exact_mod_cast sm_width hm hx
  apply Nat.le_floor
  rw [Nat.cast_add]
  linarith [ha.2, Nat.cast_nonneg (α := ℝ) (width x)]

theorem m_large : ∀ᶠ m : ℕ in atTop,
    32768 ^ 4 ≤ m ∧ 2 ≤ logb 2 m ∧ 524288 * logb 2 m ≤ m ∧
    8 * logb 2 m ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := by
  filter_upwards [eventually_ge_atTop (32768 ^ 4), log_scale 524288 (by norm_num), logb_small]
    with m hm hs h
  refine ⟨hm, hs.1, hs.2,?_⟩
  have h1 : (2 : ℝ) ^ 16 ≤ m := by exact_mod_cast (show 2 ^ 16 ≤ m by omega)
  have h2 : 8 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := by
    have h3 : (2 : ℝ) ^ 24 ≤ m := by exact_mod_cast (show 2 ^ 24 ≤ m by omega)
    apply le_trans _ (Real.rpow_le_rpow (by positivity) h3 _)
    · rw [← Real.rpow_natCast_mul (by norm_num)]
      norm_num
    · norm_num
  have h3 : (m : ℝ) ^ ((1 : ℝ) / 4) = (m : ℝ) ^ ((1 : ℝ) / 8) * (m : ℝ) ^ ((1 : ℝ) / 8) := by
    have hp : (0 : ℝ) < m := by linarith
    rw [← rpow_add hp]; norm_num
  rw [h3]
  nlinarith

end
end SortTime
