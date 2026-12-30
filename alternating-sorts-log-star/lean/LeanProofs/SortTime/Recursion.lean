import LeanProofs.SortTime.Expect
import LeanProofs.SortTime.Deviation

/-! Averaging over retained fibres and summing the errors by induction. -/
namespace SortTime
noncomputable section
open Finset Real
variable {m n : ℕ} {ι : Type} [Fintype ι]

theorem recursion (P Q : Mat m n → Prop) (W : ι → Mat m n → ℝ)
    (a b : ι → ℕ) (f : ∀ i, Fin (a i) → Fin m) (g : ∀ i, Fin (b i) → Fin n)
    (hf : ∀ i, Function.Injective (f i)) (hg : ∀ i, Function.Injective (g i))
    (h : ℕ) (R : ι → Set (Fin m)) (ha : ∀ i x, f i x ∉ R i)
    (hb : ∀ i y, h ≤ (g i y).val)
    (hex : ∀ i A B, (∀ x y, y.val < h ∨ x ∈ R i → A x y = B x y) → W i A = W i B)
    (hw : ∀ i A, 0 ≤ W i A) (hs : ∀ A, ∑ i, W i A ≤ 1)
    (L c e : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hl : ∀ i, dMean (b i) (a i) ≤ L)
    (hp : ∀ A, P A → (D A : ℝ) ≤ c) (hq : ∀ A, ¬ P A → Q A → (D A : ℝ) ≤ e)
    (hgood : ∀ A, ¬ P A → ¬ Q A → ∃ i, W i A = 1 ∧ D A ≤ D (tr (slice A (f i) (g i)))) :
    dMean m n ≤ L + prob P * c + prob Q * e := by
  refine drop_indicators (fun A => (D A : ℝ)) P Q W
    (fun i A => (D (tr (slice A (f i) (g i))) : ℝ)) L c e hL hc he hw
    (fun _ _ => Nat.cast_nonneg _) hs ?_ hp hq ?_
  · intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl i) (avg_nonneg _ (hw i)))
    have ht := exposure_independent (hf i) (hg i) h (R i) (ha i) (hb i) (W i)
      (fun B => (D B : ℝ)) (hex i)
    apply le_of_eq
    unfold dMean avg
    rw [ht, div_mul_eq_mul_div]
    have hcard : (Fintype.card (Mat (b i) (a i)) : ℝ) = 2 ^ (b i * a i) := by
      simp [Mat, ← pow_mul, Nat.mul_comm]
    rw [hcard]
  · intro A hp' hq'
    obtain ⟨i, hi, hd⟩ := hgood A hp' hq'
    exact ⟨i, hi, Nat.cast_le.mpr hd⟩

def penalty (c : ℝ) (n : ℕ) := c * (n : ℝ) ^ (-(1 : ℝ) / 8)

theorem penalty_anti {c : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (hmn : m ≤ n) :
    penalty c n ≤ penalty c m :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast hmn) (by norm_num)) hc

theorem penalty_gap {c : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (h : 256 * m ≤ n) :
    2 * penalty c n ≤ penalty c m := by
  have he : (256 : ℝ) ^ (-(1 : ℝ) / 8) = 1 / 2 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have ha := penalty_anti hc (by omega : 0 < 256 * m) h
  refine le_trans (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)) ?_
  unfold penalty
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  simp only [Nat.cast_ofNat]
  rw [he]
  exact le_of_eq (by ring)

theorem D_crude (A : Mat m n) : D A ≤ 2 * n + 2 + 2 * n ^ 8 := by
  have h : U A ≤ T A := rows_bound A (U_mem A)
  have := T_bound A
  have hl := logStar_le (n ^ 8)
  unfold D; omega

theorem dMean_crude (m n : ℕ) : dMean m n ≤ (2 * n + 2 + 2 * n ^ 8 : ℕ) := by
  refine le_trans (avg_mono (g := fun _ => ((2 * n + 2 + 2 * n ^ 8 : ℕ) : ℝ))
    (fun A : Mat m n => Nat.cast_le.mpr (D_crude A))) ?_
  exact (avg_const _).le

def Admissible (m n : ℕ) :=
  64 * Real.logb 2 n ≤ m ∧ (m : ℝ) ≤ 4096 * Real.logb 2 n

def RectStep (c : ℝ) (N : ℕ) : Prop :=
  ∀ m n, N < n → Admissible m n →
    0 < m ∧ 256 * m ≤ n ∧
    ∀ L : ℝ, 0 ≤ L → (∀ b a, 0 < a → a ≤ m → Admissible b a → dMean b a ≤ L) →
      dMean m n ≤ L + penalty c m

theorem uniform_D {c : ℝ} {N : ℕ} (hc : 0 ≤ c) (step : RectStep c N) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ m n, Admissible m n → dMean m n ≤ H := by
  let B : ℝ := ((2 * N + 2 + 2 * N ^ 8 : ℕ) : ℝ)
  let H := B + 2 * c
  have hB : 0 ≤ B := by unfold B; positivity
  have bound (k : ℕ) (hk : 0 < k) : penalty c k ≤ c := by
    have := penalty_anti hc (m := 1) (by decide) hk
    simpa [penalty] using this
  have hi (n m : ℕ) (hn : 0 < n) (ha : Admissible m n) :
      dMean m n ≤ H - 2 * penalty c n := by
    induction n using Nat.strong_induction_on generalizing m with
    | ind n ih =>
      by_cases h : N < n
      · obtain ⟨hm, hmn, hs⟩ := step m n h ha
        have hg := penalty_gap hc hm hmn
        refine le_trans (hs (H - 2 * penalty c m) (by unfold H; linarith [bound m hm]) ?_) (by linarith)
        intro b a ha' ham hb
        exact (ih a (by omega) b ha' hb).trans (by linarith [penalty_anti hc ha' ham])
      · have hb : dMean m n ≤ B := by
          refine (dMean_crude m n).trans (Nat.cast_le.mpr ?_)
          have := Nat.pow_le_pow_left (le_of_not_gt h) 8
          omega
        unfold H
        linarith [bound n hn]
  refine ⟨H, by unfold H; positivity, fun m n ha => ?_⟩
  by_cases hn : 0 < n
  · exact (hi n m hn ha).trans (sub_le_self _ (by unfold penalty; positivity))
  · have hb : dMean m n ≤ B := by
      refine (dMean_crude m n).trans (Nat.cast_le.mpr ?_)
      have := Nat.pow_le_pow_left (show n ≤ N by omega) 8
      omega
    unfold H; linarith

end
end SortTime
