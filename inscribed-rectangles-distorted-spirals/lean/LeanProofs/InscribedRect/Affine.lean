import Mathlib

/-!
# Midpoint-preserving maps are affine on an interval

Used in Lemma 9.2: the translation map `U_h` preserves midpoints, hence is affine. We prove that a function
continuous on `[a, b]` and satisfying `g ((x + y) / 2) = (g x + g y) / 2` there is affine. The proof follows the
usual route: the difference from the chord vanishes at the dyadic points by induction, hence everywhere by
continuity.
-/

namespace InscribedRect

open Filter Topology

theorem affine_of_midpoint {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc a b))
    (hmid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, g ((x + y) / 2) = (g x + g y) / 2) :
    ∀ x ∈ Set.Icc a b, g x = g a + (g b - g a) / (b - a) * (x - a) := by
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  set m := (g b - g a) / (b - a) with hm
  set h : ℝ → ℝ := fun x => g x - (g a + m * (x - a)) with hh
  have hmid' : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, h ((x + y) / 2) = (h x + h y) / 2 := by
    intro x hx y hy
    simp only [hh]
    rw [hmid x hx y hy]
    ring
  have ha : h a = 0 := by simp [hh]
  have hb : h b = 0 := by
    simp only [hh, hm]
    field_simp
    ring
  have mem : ∀ n l : ℕ, l ≤ 2 ^ n → a + (b - a) * ((l : ℝ) / 2 ^ n) ∈ Set.Icc a b := by
    intro n l hl
    have h0 : (0 : ℝ) ≤ (l : ℝ) / 2 ^ n := by positivity
    have h1 : (l : ℝ) / 2 ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hl
    constructor <;> nlinarith
  have dy : ∀ n : ℕ, ∀ j : ℕ, j ≤ 2 ^ n → h (a + (b - a) * ((j : ℝ) / 2 ^ n)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro j hj
      simp only [pow_zero] at hj
      interval_cases j
      · simp [ha]
      · simpa using hb
    | succ n ih =>
      intro j hj
      rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
      · have hi : i ≤ 2 ^ n := by rw [pow_succ] at hj; omega
        have e : a + (b - a) * (((2 * i : ℕ) : ℝ) / 2 ^ (n + 1)) = a + (b - a) * ((i : ℝ) / 2 ^ n) := by
          push_cast; rw [pow_succ]; field_simp
        rw [e]; exact ih i hi
      · have hi : i + 1 ≤ 2 ^ n := by rw [pow_succ] at hj; omega
        have e : a + (b - a) * (((2 * i + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) =
            ((a + (b - a) * ((i : ℝ) / 2 ^ n)) + (a + (b - a) * (((i + 1 : ℕ) : ℝ) / 2 ^ n))) / 2 := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [e, hmid' _ (mem n i (by omega)) _ (mem n (i + 1) hi), ih i (by omega), ih (i + 1) hi]
        norm_num
  intro x hx
  have hcont : ContinuousOn h (Set.Icc a b) :=
    hg.sub (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  set t := (x - a) / (b - a) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith [hx.2])
  have hx' : x = a + (b - a) * t := by rw [ht]; field_simp; ring
  set q : ℕ → ℝ := fun n => (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / 2 ^ n with hq
  have hfl : ∀ n : ℕ, ⌊(2 : ℝ) ^ n * t⌋₊ ≤ 2 ^ n := by
    intro n
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
  have hq_le : ∀ n, q n ≤ t := by
    intro n
    simp only [hq]
    rw [div_le_iff₀ (by positivity)]
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 ^ n * t by positivity)
    linarith
  have hq_ge : ∀ n, t - (1 / 2) ^ n ≤ q n := by
    intro n
    simp only [hq]
    rw [le_div_iff₀ (by positivity)]
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
    have e : (t - (1 / 2) ^ n) * 2 ^ n = 2 ^ n * t - 1 := by
      rw [sub_mul, one_div_pow, div_mul_cancel₀ _ (by positivity)]; ring
    rw [e]; linarith
  have hq_lim : Tendsto q atTop (𝓝 t) := by
    have hl : Tendsto (fun n : ℕ => t - (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using (tendsto_const_nhds (x := t)).sub this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hq_ge hq_le
  set s : ℕ → ℝ := fun n => a + (b - a) * q n with hs
  have hs_lim : Tendsto s atTop (𝓝 x) := by
    rw [hx']
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hq_lim)
  have hs_mem : ∀ n, s n ∈ Set.Icc a b := fun n => mem n _ (hfl n)
  have hzero : ∀ n, h (s n) = 0 := fun n => dy n _ (hfl n)
  have hcomp : Tendsto (h ∘ s) atTop (𝓝 (h x)) :=
    (hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Eventually.of_forall hs_mem⟩)
  have h0 : h x = 0 := by
    have hc : (h ∘ s) = fun _ => (0 : ℝ) := funext hzero
    rw [hc] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds
  simp only [hh] at h0
  linarith

end InscribedRect
