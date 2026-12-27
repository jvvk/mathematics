import LeanProofs.CubeTiling.Regular

/-!
# A bilinear character bound (used in Lemma 5.2(2))
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M : ℕ} [NeZero M]

/-- Parseval for the indicator of an injective family. -/
theorem parseval_inj {m : ℕ} (a : Fin m → ZMod M) (ha : Function.Injective a) :
    ∑ χ : AddChar (ZMod M) ℂ, ‖∑ i, χ (a i)‖ ^ 2 = M * m := by
  have h : ∀ χ : AddChar (ZMod M) ℂ, ((‖∑ i, χ (a i)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, χ (a i - a j) := by
    intro χ
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_comm]
  have : ((∑ χ : AddChar (ZMod M) ℂ, ‖∑ i, χ (a i)‖ ^ 2 : ℝ) : ℂ) = (M * m : ℝ) := by
    rw [Complex.ofReal_sum]
    simp only [h]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ χ : AddChar (ZMod M) ℂ, ∑ j, χ (a i - a j) = M := by
      intro i
      rw [Finset.sum_comm]
      simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, ha.eq_iff, ZMod.card]
      simp
    simp only [this]; simp; ring
  exact_mod_cast this

/-- If all nontrivial Fourier coefficients of `g` are at most `W` and `g` has sum zero, then its
sum over a product of two injective families of size `m` is at most `W * m`. -/
theorem bilinear_bound {m : ℕ} (g : ZMod M → ℝ) {W : ℝ} (hW : 0 ≤ W) (h0 : ∑ z, g z = 0)
    (hg : ∀ χ : AddChar (ZMod M) ℂ, χ ≠ 1 → ‖∑ z, (g z : ℂ) * χ z‖ ≤ W)
    (a b : Fin m → ZMod M) (ha : Function.Injective a) (hb : Function.Injective b) :
    |∑ i, ∑ j, g (a i + b j)| ≤ W * m := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  let G : AddChar (ZMod M) ℂ → ℂ := fun χ => ∑ z, (g z : ℂ) * χ z
  have hG : ∀ χ, ‖G χ‖ ≤ W := by
    intro χ
    by_cases h : χ = 1
    · subst h
      have : G 1 = 0 := by simp only [G, AddChar.one_apply, mul_one]; exact_mod_cast h0
      rw [this, norm_zero]; exact hW
    · exact hg χ h
  have inv : ∀ x, (M : ℂ) * g x = ∑ χ : AddChar (ZMod M) ℂ, G χ * χ (-x) := by
    intro x
    simp only [G, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero, ZMod.card]
    simp [mul_comm]
  have key : (M : ℂ) * (∑ i, ∑ j, g (a i + b j) : ℝ) =
      ∑ χ : AddChar (ZMod M) ℂ, G χ * ((∑ i, χ (-a i)) * ∑ j, χ (-b j)) := by
    calc (M : ℂ) * (∑ i, ∑ j, g (a i + b j) : ℝ)
        = ∑ i, ∑ j, ∑ χ : AddChar (ZMod M) ℂ, G χ * (χ (-a i) * χ (-b j)) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inv]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [neg_add, AddChar.map_add_eq_mul]
      _ = ∑ i, ∑ χ : AddChar (ZMod M) ℂ, ∑ j, G χ * (χ (-a i) * χ (-b j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ χ : AddChar (ZMod M) ℂ, ∑ i, ∑ j, G χ * (χ (-a i) * χ (-b j)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hna : Function.Injective fun i => - a i := fun i j h => ha (neg_injective h)
  have hnb : Function.Injective fun i => - b i := fun i j h => hb (neg_injective h)
  have bound : ‖∑ χ : AddChar (ZMod M) ℂ, G χ * ((∑ i, χ (-a i)) * ∑ j, χ (-b j))‖ ≤
      W * (M * m) := by
    calc _ ≤ ∑ χ : AddChar (ZMod M) ℂ, W * ((‖∑ i, χ (-a i)‖ ^ 2 + ‖∑ j, χ (-b j)‖ ^ 2) / 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
          rw [norm_mul, norm_mul]
          refine mul_le_mul (hG χ) ?_ (by positivity) hW
          nlinarith [sq_nonneg (‖∑ i, χ (-a i)‖ - ‖∑ j, χ (-b j)‖)]
      _ = _ := by
          rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
            parseval_inj _ hna, parseval_inj _ hnb]; ring
  rw [← key, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at bound
  nlinarith

end CubeTiling
