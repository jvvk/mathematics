import Mathlib
import LeanProofs.InvolutionGrothendieck.IGCore

open IGF

namespace IG

section Op

variable {S : Type*} [CommRing S] [IsDomain S]

lemma X_ne_X_succ (d : ℕ) : (MvPolynomial.X d : P S) ≠ MvPolynomial.X (d + 1) := by
  intro h
  exact absurd (MvPolynomial.X_injective h) (by omega)

lemma swapP_add (d : ℕ) (f g : P S) : swapP d (f + g) = swapP d f + swapP d g := by
  simp [swapP]

lemma swapP_mul (d : ℕ) (f g : P S) : swapP d (f * g) = swapP d f * swapP d g := by
  simp [swapP]

lemma swapP_C (d : ℕ) (a : S) : swapP d (MvPolynomial.C a : P S) = MvPolynomial.C a := by
  simp [swapP]

lemma swapP_X (d i : ℕ) :
    swapP d (MvPolynomial.X i : P S) = MvPolynomial.X (Equiv.swap d (d + 1) i) := by
  simp [swapP]

lemma dvd_sub_swap (d : ℕ) (f : P S) :
    (MvPolynomial.X d - MvPolynomial.X (d + 1) : P S) ∣ f - swapP d f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [swapP_C]
  | add p q hp hq =>
    rw [swapP_add]
    have := dvd_add hp hq
    convert this using 1
    ring
  | mul_X p i hp =>
    rw [swapP_mul, swapP_X]
    have h1 : (MvPolynomial.X d - MvPolynomial.X (d + 1) : P S) ∣
        MvPolynomial.X i - MvPolynomial.X (Equiv.swap d (d + 1) i) := by
      rw [Equiv.swap_apply_def]
      split_ifs with h2 h3
      · subst h2; exact dvd_refl _
      · subst h3; exact ⟨-1, by ring⟩
      · simp
    have := dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X i))
      (dvd_mul_of_dvd_right h1 (swapP d p))
    convert this using 1
    ring

lemma isD_exists (β : S) (d : ℕ) (f : P S) : ∃ g, IsD β d f g := by
  obtain ⟨q, hq⟩ := dvd_sub_swap d f
  refine ⟨-(MvPolynomial.C β) * f + (1 + MvPolynomial.C β * MvPolynomial.X d) * q, ?_⟩
  unfold IsD
  rw [hq]
  ring

lemma isD_unique {β : S} {d : ℕ} {f g g' : P S} (h : IsD β d f g) (h' : IsD β d f g') :
    g = g' := by
  unfold IsD at h h'
  have h0 : (MvPolynomial.X d - MvPolynomial.X (d + 1) : P S) ≠ 0 :=
    sub_ne_zero.2 (X_ne_X_succ d)
  apply mul_left_cancel₀ h0
  rw [h, h']

lemma isD_add {β : S} {d : ℕ} {f f' g g' : P S} (h : IsD β d f g) (h' : IsD β d f' g') :
    IsD β d (f + f') (g + g') := by
  unfold IsD at *
  rw [swapP_add]
  linear_combination h + h'

lemma isD_zero (β : S) (d : ℕ) : IsD β d (0 : P S) 0 := by
  unfold IsD
  have : swapP d (0 : P S) = 0 := by simp [swapP]
  rw [this]
  ring

lemma isD_smul {β : S} {d : ℕ} {f g : P S} (h : IsD β d f g) :
    IsD β d (MvPolynomial.C β * f) (MvPolynomial.C β * g) := by
  unfold IsD at *
  rw [swapP_mul, swapP_C]
  linear_combination (MvPolynomial.C β) * h

/-- The divided difference operator as an additive endomorphism. -/
noncomputable def Dop (β : S) (d : ℕ) : P S →+ P S :=
  AddMonoidHom.mk' (fun f => Classical.choose (isD_exists β d f)) (by
    intro a b
    exact isD_unique (Classical.choose_spec (isD_exists β d (a + b)))
      (isD_add (Classical.choose_spec (isD_exists β d a))
        (Classical.choose_spec (isD_exists β d b))))

theorem Dop_spec (β : S) (d : ℕ) (f : P S) : IsD β d f (Dop β d f) :=
  Classical.choose_spec (isD_exists β d f)

/-- Uniqueness: if `IsD β d f g` then `Dop β d f = g`. -/
theorem Dop_eq_of_IsD {β : S} {d : ℕ} {f g : P S} (h : IsD β d f g) :
    Dop β d f = g :=
  isD_unique (Dop_spec β d f) h

theorem Dop_C_mul (β : S) (d : ℕ) (f : P S) :
    Dop β d (MvPolynomial.C β * f) = MvPolynomial.C β * Dop β d f :=
  Dop_eq_of_IsD (isD_smul (Dop_spec β d f))

theorem exists_Dop (β : S) (d : ℕ) :
    ∃ D : P S →+ P S, (∀ f, IsD β d f (D f)) ∧
      ∀ f, D (MvPolynomial.C β * f) = MvPolynomial.C β * D f :=
  ⟨Dop β d, Dop_spec β d, Dop_C_mul β d⟩

end Op

end IG

#print axioms IG.exists_Dop
#print axioms IG.Dop_eq_of_IsD
#print axioms IG.X_ne_X_succ
