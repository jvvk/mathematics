import SawBound.Computed
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound

def scaled (n : ℕ) := unit n * unit 1

theorem scaled_mono : Monotone scaled := by
  intro a b h
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) S_pos.le)) le_rfl

theorem scaled_mul (a b : ℕ) : scaled (a*b) = unit a * unit b := by
  unfold scaled unit
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  congr 1
  ring

theorem scaled_interval (a : ℕ) (s : Finset ℕ) (f g : ℕ → ℕ) :
    scaled (a*S + ∑ i ∈ s, f i * g i) = unit a + ∑ i ∈ s, unit (f i) * unit (g i) := by
  have e : unit S = 1 := by rw [unit,div_self S_pos.ne', ENNReal.ofReal_one]
  have h : ∀ i, unit (f i * g i) * unit 1 = unit (f i) * unit (g i) :=
    fun i => scaled_mul _ _
  have z' : unit (a*S) * unit 1 = unit a := by
    change scaled _ = _
    rw [scaled_mul,e,mul_one]
  simp only [scaled,unit_add,unit_sum,add_mul,sum_mul,z',h]

theorem width_interval (g : SingleCuts) (b : BCounts) (d : ℕ) (hd : d ∈ Ico 1 18) :
    unit (Ilo d) ≤ I X d ∧ I X d ≤ unit (Ihi d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    let rest := ∑ i ∈ Ico 1 d, I X i * B X (d-i)
    have er : B X d = I X d + rest := eq1B g X d
    have hf : rest ≠ ∞ := by
      have hfin : B X d ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b d hd).2
      rw [er] at hfin
      exact (ENNReal.add_ne_top.mp hfin).2
    have hmem (i) (hi : i ∈ Ico 1 d) : i ∈ Ico 1 18 ∧ d-i ∈ Ico 1 18 := by
      simp only [mem_Ico] at hi hd ⊢
      omega
    obtain ⟨h₁,h₂⟩ := b_arithmetic d hd
    have lo := scaled_mono h₁
    have hi := scaled_mono h₂
    have e (a : ℕ) : scaled (a*S) = unit a := by
      rw [scaled_mul,show unit S = 1 by rw [unit,div_self S_pos.ne',ENNReal.ofReal_one],mul_one]
    rw [scaled_interval,e] at lo
    rw [scaled_interval,e] at hi
    constructor
    · apply ENNReal.le_of_add_le_add_right hf
      rw [← er]
      refine le_trans (add_le_add le_rfl ?_) (lo.trans (b d hd).1)
      apply sum_le_sum
      intro i h
      exact mul_le_mul' (ih i (mem_Ico.mp h).2 (hmem i h).1).2 (b _ (hmem i h).2).2
    · apply ENNReal.le_of_add_le_add_right hf
      rw [← er]
      refine ((b d hd).2.trans hi).trans (add_le_add le_rfl ?_)
      apply sum_le_sum
      intro i h
      exact mul_le_mul' (ih i (mem_Ico.mp h).2 (hmem i h).1).1 (b _ (hmem i h).2).1
end SawBound
