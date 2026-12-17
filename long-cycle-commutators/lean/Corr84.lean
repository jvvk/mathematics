import Orbit84
import Sum84
import Sign84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem corr_zero {A B : Sub n} (h : 1 < (A \ B).card) : corr A B = 0 := by
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h
  rw [Finset.mem_sdiff] at hx hy
  obtain ⟨hs, hv⟩ := val_swap hx.1 hy.1 hne
  have hfix : ∀ z ∈ B, (swap x y) z = (1 : G n) z := by
    intro z hz
    have h1 : z ≠ x := fun e => hx.2 (by rw [← e]; exact hz)
    have h2 : z ≠ y := fun e => hy.2 (by rw [← e]; exact hz)
    simp [swap_apply_of_ne_of_ne h1 h2]
  have hsB : Stable B (swap x y) := (act_eq hfix).trans (act_one B)
  have hvB : valS B (swap x y) = 1 := (val_eq hfix).trans (val_one B)
  have key : ∑ g : G n, valS A g * valS B g
      = ∑ g : G n, -(valS A g * valS B g) :=
    Fintype.sum_equiv (Equiv.mulLeft (swap x y)) _ _ (fun g => by
      simp only [Equiv.coe_mulLeft]
      rw [val_mul hs, val_mul hsB, hv, hvB]; ring)
  rw [Finset.sum_neg_distrib] at key
  unfold corr
  linarith

theorem corr_symm (A B : Sub n) : corr A B = corr B A := by
  unfold corr
  exact Finset.sum_congr rfl fun g _ => mul_comm _ _

theorem corr_mass {A B : Sub n} (h : (A \ B).card ≤ 1) (h' : (B \ A).card ≤ 1) :
    corr A B = mass A B := by
  unfold corr mass
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hA : Stable A g
  · by_cases hB : Stable B g
    · have hf : fixPair g (A, B) = (A, B) := Prod.ext hA hB
      rw [ite_eq_left hf]
      have h1 := Finset.card_le_one.mp h
      have h2 := Finset.card_le_one.mp h'
      have hfixA : ∀ x ∈ A, x ∉ B → g x = x := by
        intro x hxA hxB
        have m1 : g x ∈ A \ B := by
          rw [Finset.mem_sdiff]
          exact ⟨((stable_iff A g).mp hA x).mpr hxA,
            fun hh => hxB (((stable_iff B g).mp hB x).mp hh)⟩
        exact h1 _ m1 x (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
      have hfixB : ∀ x ∈ B, x ∉ A → g x = x := by
        intro x hxB hxA
        have m1 : g x ∈ B \ A := by
          rw [Finset.mem_sdiff]
          exact ⟨((stable_iff B g).mp hB x).mpr hxB,
            fun hh => hxA (((stable_iff A g).mp hA x).mp hh)⟩
        exact h2 _ m1 x (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)
      have hc : cut A g hA = cut B g hB := by
        ext x
        by_cases xa : x ∈ A <;> by_cases xb : x ∈ B
        · rw [cut_in _ _ _ xa, cut_in _ _ _ xb]
        · rw [cut_in _ _ _ xa, cut_out _ _ _ xb, hfixA x xa xb]
        · rw [cut_out _ _ _ xa, cut_in _ _ _ xb, hfixB x xb xa]
        · rw [cut_out _ _ _ xa, cut_out _ _ _ xb]
      have hv : valS A g = valS B g := by
        simp only [valS, dite_eq_left hA, dite_eq_left hB, hc]
      rw [← hv]
      exact val_sq A g hA
    · have hf : ¬ fixPair g (A, B) = (A, B) := fun e => hB (congrArg Prod.snd e)
      rw [ite_eq_right hf]
      have : valS B g = 0 := by simp only [valS, dite_eq_right hB]
      rw [this, mul_zero]
  · have hf : ¬ fixPair g (A, B) = (A, B) := fun e => hA (congrArg Prod.fst e)
    rw [ite_eq_right hf]
    have : valS A g = 0 := by simp only [valS, dite_eq_right hA]
    rw [this, zero_mul]

end Long
