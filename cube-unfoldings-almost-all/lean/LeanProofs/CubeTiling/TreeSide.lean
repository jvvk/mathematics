import LeanProofs.CubeTiling.Events

/-!
# Almost every tree is typical (Proposition 11.1)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real Filter
open scoped Classical Topology

/-- What is needed of the tree and the pairing. -/
def TreeGood {V : Type} [Fintype V] (N K : ℕ) (θ β : ℝ) (q : V → Option V) (μ : V → V) : Prop :=
  NoThree q μ ∧ ∀ (I : Type) [Fintype I] (ax : V → I) (o : V), RT q o →
    (∀ i, #(univ.filter fun z => ax z = i) ≤ 6) →
    (∀ v, Le q (μ v) v → ∃ z, q z = some (μ v) ∧ Le q z v ∧ ax z = ax v) →
    ∃ mm nc B1 B2 B3, Skel q μ (skel q K) o (fl q (skel q K) μ) mm ∧
      Typical N q o μ ax (skel q K) (fl q (skel q K) μ) K mm nc B1 B2 B3 θ β

theorem ev_log (a : ℝ) : ∀ᶠ N : ℕ in atTop, a ≤ log N :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop a

theorem ev_nat (a : ℝ) : ∀ᶠ N : ℕ in atTop, a ≤ (N : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop a

/-- `N ^ (a - b)` is eventually small. -/
theorem ev_rpow {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ a ≤ c * (N : ℝ) ^ b := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop c⁻¹, eventually_gt_atTop 0] with N h2 h3
  have hN : (0 : ℝ) < N := by exact_mod_cast h3
  rw [Real.rpow_sub hN, le_div_iff₀ (by positivity)] at h2
  calc (N : ℝ) ^ a = c * (c⁻¹ * (N : ℝ) ^ a) := by field_simp
    _ ≤ _ := by gcongr

theorem ev_log_sq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, log N ^ 2 ≤ c * (N : ℝ) ^ b := by
  have h := (isLittleO_log_rpow_atTop (r := b / 2) (by linarith)).bound (Real.sqrt_pos.2 hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with N h2 h3
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast h3
  have h0 : 0 ≤ log (N : ℝ) := Real.log_nonneg hN
  have hp : (0 : ℝ) ≤ (N : ℝ) ^ (b / 2) := by positivity
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg hp] at h2
  calc log (N : ℝ) ^ 2 ≤ (√c * (N : ℝ) ^ (b / 2)) ^ 2 := by gcongr
    _ = c * (N : ℝ) ^ b := by
        rw [mul_pow, Real.sq_sqrt hc.le, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 2; push_cast; ring

/-- The height bound. -/
def hgt (N : ℕ) : ℕ := ⌈(N : ℝ) ^ (3 / 5 : ℝ)⌉₊

theorem hgt_le {N : ℕ} (hN : 1 ≤ N) : (hgt N : ℝ) ≤ 2 * (N : ℝ) ^ (3 / 5 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) by positivity)).le
  unfold hgt; linarith

theorem hgt_pos {N : ℕ} (hN : 1 ≤ N) : 0 < hgt N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  exact Nat.ceil_pos.2 (by positivity)

theorem ev_hgt {c : ℝ} (hc : 0 < c) : ∀ᶠ N : ℕ in atTop, (hgt N : ℝ) ≤ c * N := by
  filter_upwards [ev_rpow (a := 3 / 5) (b := 1) (c := c / 2) (by norm_num) (by positivity),
    eventually_ge_atTop 1] with N h1 h2
  rw [Real.rpow_one] at h1
  have := hgt_le h2
  linarith

theorem ev_height {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * exp (-(hgt N : ℝ) ^ 2 / (2 * N)) ≤ δ := by
  filter_upwards [ev_log_sq (b := 1 / 5) (c := 1 / 8) (by norm_num) (by norm_num), ev_log 4,
    ev_nat δ⁻¹, eventually_ge_atTop 1] with N h1 h2 h3 h4
  have hN : (0 : ℝ) < N := by exact_mod_cast h4
  have h5 : (N : ℝ) ^ (6 / 5 : ℝ) ≤ (hgt N : ℝ) ^ 2 := by
    calc (N : ℝ) ^ (6 / 5 : ℝ) = ((N : ℝ) ^ (3 / 5 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  have h6 : 2 * log N ≤ (hgt N : ℝ) ^ 2 / (2 * N) := by
    rw [le_div_iff₀ (by positivity)]
    have h7 : (N : ℝ) ^ (6 / 5 : ℝ) = (N : ℝ) ^ (1 / 5 : ℝ) * N := by
      rw [← Real.rpow_add_one hN.ne']; norm_num
    rw [h7] at h5
    have h8 : 4 * log N ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by nlinarith
    nlinarith
  calc (N : ℝ) * exp (-(hgt N : ℝ) ^ 2 / (2 * N)) ≤ N * exp (-(2 * log N)) := by
        gcongr; rw [neg_div]; linarith
    _ = (N : ℝ)⁻¹ := by
        rw [show -(2 * log (N : ℝ)) = -log N + -log N by ring, Real.exp_add, Real.exp_neg, Real.exp_log hN]
        field_simp
    _ ≤ δ := inv_le_of_inv_le₀ hδ h3

theorem ev_three {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 8 * (hgt N : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ δ := by
  filter_upwards [ev_rpow (a := 9 / 5) (b := 2) (c := δ / 64) (by norm_num) (by positivity),
    eventually_ge_atTop 1] with N h1 h2
  have hN : (0 : ℝ) < N := by exact_mod_cast h2
  rw [div_le_iff₀ (by positivity)]
  have h3 : (hgt N : ℝ) ^ 3 ≤ 8 * (N : ℝ) ^ (9 / 5 : ℝ) := by
    calc (hgt N : ℝ) ^ 3 ≤ (2 * (N : ℝ) ^ (3 / 5 : ℝ)) ^ 3 := by gcongr; exact hgt_le h2
      _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (3 / 5 : ℝ)), ← Real.rpow_mul hN.le]; norm_num
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  push_cast at h1
  nlinarith

/-- The size of the clusters. -/
def msz (Λ : ℝ) (N : ℕ) : ℕ := ⌊log N / Λ⌋₊ + 1

/-- The numerical conditions on the cluster size. -/
theorem ev_msz {θ Λ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hΛ : 12 ≤ Λ) (hΛθ : 480 * log (1 / θ) ≤ Λ) :
    ∀ᶠ N : ℕ in atTop, (6 * msz Λ N : ℝ) ≤ log N ∧ exp (-Λ) ^ msz Λ N * N < 1 ∧
      4 * msz Λ N < N ∧
      ∀ g ≤ 6 * msz Λ N, 12 * (48 * (msz Λ N : ℝ) ^ 2) + 2 * (N : ℝ) ^ (15 / 16 : ℝ) ≤ θ ^ g * N / 2 := by
  filter_upwards [ev_log 12, ev_log_sq (b := 15 / 16) (c := 1 / 576) (by norm_num) (by norm_num),
    ev_rpow (a := 15 / 16) (b := 79 / 80) (c := θ ^ 6 / 6) (by norm_num) (by positivity),
    eventually_ge_atTop 1] with N h2 h3 h4 h5
  have hN : (0 : ℝ) < N := by exact_mod_cast h5
  have hL : 0 < Λ := by linarith
  have a1 : (msz Λ N : ℝ) ≤ log N / Λ + 1 := by
    unfold msz; push_cast
    linarith [Nat.floor_le (show 0 ≤ log (N : ℝ) / Λ by positivity)]
  have a2 : log N / Λ < msz Λ N := by unfold msz; push_cast; exact Nat.lt_floor_add_one _
  have a3 : log N / Λ ≤ log N / 12 := by gcongr
  have a4 : (6 * msz Λ N : ℝ) ≤ log N := by linarith
  refine ⟨a4, ?_, ?_, fun g hg => ?_⟩
  · rw [← Real.exp_nat_mul]
    calc exp ((msz Λ N : ℕ) * -Λ) * N < exp (-log N) * N := by
          gcongr
          rw [div_lt_iff₀ hL] at a2; linarith
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hN, inv_mul_cancel₀ hN.ne']
  · have : (4 * msz Λ N : ℝ) < N := by
      have := Real.log_le_sub_one_of_pos hN
      linarith
    exact_mod_cast this
  · have b1 : θ ^ (6 * msz Λ N) ≤ θ ^ g := pow_le_pow_of_le_one h0.le h1 hg
    have hl : 0 ≤ log (1 / θ) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
    have b2 : θ ^ 6 * (N : ℝ) ^ (-(1 / 80) : ℝ) ≤ θ ^ (6 * msz Λ N) := by
      have e1 : θ = exp (-log (1 / θ)) := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log h0]
      have e2 : (N : ℝ) ^ (-(1 / 80) : ℝ) = exp (log N * (-(1 / 80))) := Real.rpow_def_of_pos hN _
      rw [e2]
      nth_rewrite 1 [e1]
      nth_rewrite 2 [e1]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      gcongr
      push_cast
      have c1 : log N / Λ * log (1 / θ) ≤ log N / 480 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hL (by norm_num)]
        have : 0 ≤ log (N : ℝ) := by linarith
        nlinarith
      have c2 := mul_le_mul_of_nonneg_right a1 hl
      nlinarith
    have b3 : (N : ℝ) ^ (-(1 / 80) : ℝ) * N = (N : ℝ) ^ (79 / 80 : ℝ) := by
      rw [← Real.rpow_add_one hN.ne']; norm_num
    have b4 : 576 * (msz Λ N : ℝ) ^ 2 ≤ (N : ℝ) ^ (15 / 16 : ℝ) := by
      have : (msz Λ N : ℝ) ≤ log N := by
        have : (0 : ℝ) ≤ msz Λ N := Nat.cast_nonneg _
        linarith
      have : (msz Λ N : ℝ) ^ 2 ≤ log N ^ 2 := by gcongr
      linarith
    calc _ ≤ 3 * (N : ℝ) ^ (15 / 16 : ℝ) := by linarith
      _ ≤ 3 * (θ ^ 6 / 6 * (N : ℝ) ^ (79 / 80 : ℝ)) := by gcongr
      _ = θ ^ 6 * (N : ℝ) ^ (-(1 / 80) : ℝ) * N / 2 := by rw [← b3]; ring
      _ ≤ θ ^ g * N / 2 := by gcongr; exact b2.trans b1

end CubeTiling
