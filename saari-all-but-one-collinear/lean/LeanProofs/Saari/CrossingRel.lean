import LeanProofs.Saari.Jets
import LeanProofs.Saari.RootCount

/-!
# The crossing relation

At time `t` all bodies are on the real axis, and all bodies but `o` are collinear at every time.
The first four derivatives of the collinearity determinants give the relation (2) of the paper.
Combined with the root count it shows that the velocities are perpendicular to the line, except
possibly when there are exactly five bodies.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ}

/-- All bodies are on the real axis at time `t`; all but `o` are on one line at every time. -/
structure RealCrossing (m : B → ℝ) (s : Set ℝ) (q v a : ℝ → B → ℂ) (o : B) (t : ℝ) (X : B → ℝ) :
    Prop where
  solution : Solution m s q v a
  mem : t ∈ s
  line : ∀ r ∈ s, ∀ i j n, i ≠ o → j ≠ o → n ≠ o →
    (conj (q r j - q r i) * (q r n - q r i)).im = 0
  position : ∀ i, q t i = X i

/-- `g` agrees with an affine function of `X` away from `o`. -/
def Aff (o : B) (X g : B → ℝ) : Prop := ∃ A C, ∀ i, i ≠ o → g i = A + C * X i

omit [Fintype B] [DecidableEq B] in
lemma aff_of_triple {o k l : B} {X g : B → ℝ} (hk : k ≠ o) (hl : l ≠ o) (hX : X k ≠ X l)
    (h : ∀ i j n, i ≠ o → j ≠ o → n ≠ o →
      (X j - X i) * (g n - g i) = (g j - g i) * (X n - X i)) : Aff o X g := by
  have hd : X l - X k ≠ 0 := sub_ne_zero.2 hX.symm
  refine ⟨g k - (g l - g k) / (X l - X k) * X k, (g l - g k) / (X l - X k), fun i hi ↦ ?_⟩
  have := h k l i hk hl hi
  field_simp; linarith

lemma ker_neg (x : ℝ) : ker (-x) = ker x := by rw [ker, ker, abs_neg]

/-- The accelerations on the line. -/
noncomputable def lineForce (m X : B → ℝ) (i : B) : ℝ := ∑ j, m j * ((X j - X i) * ker (X j - X i))

/-- Third derivatives on the line, real parts. -/
noncomputable def jerkRe (m X α : B → ℝ) (i : B) : ℝ :=
  ∑ j, m j * (-2 * (α j - α i) * ker (X j - X i))

/-- Third derivatives on the line, imaginary parts. -/
noncomputable def jerkIm (m X β : B → ℝ) (i : B) : ℝ := ∑ j, m j * ((β j - β i) * ker (X j - X i))

/-- Fourth derivatives on the line, imaginary parts. -/
noncomputable def snapIm (m X α β : B → ℝ) (i : B) : ℝ :=
  ∑ j, m j * (-6 * (α j - α i) * (β j - β i) / (X j - X i) * ker (X j - X i))

/-- Fourth derivatives on the line, real parts. -/
noncomputable def snapRe (m X α β F : B → ℝ) (i : B) : ℝ :=
  ∑ j, m j * ((-2 * (F j - F i) + (6 * (α j - α i) ^ 2 - 3 * (β j - β i) ^ 2) / (X j - X i))
    * ker (X j - X i))

namespace RealCrossing

variable {o : B} {t : ℝ} {X : B → ℝ} (h : RealCrossing m s q v a o t X)
include h

lemma injective : Function.Injective X := fun i j e ↦
  h.solution.regular t h.mem (by rw [h.position, h.position, e])

lemma force : ∀ i, a t i = (lineForce m X i : ℂ) := fun i ↦ by
  rw [h.solution.force_eq h.mem i, lineForce, ofReal_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [h.position, h.position, ← ofReal_sub, pull_real, Complex.real_smul, ← ofReal_mul]

lemma jerk_parts (i : B) :
    (jerk m (q t) (v t) i).re = jerkRe m X (fun i ↦ (v t i).re) i ∧
    (jerk m (q t) (v t) i).im = jerkIm m X (fun i ↦ (v t i).im) i := by
  have key : ∀ j, (pull₁ (q t j - q t i) (v t j - v t i)).re
        = -2 * ((v t j).re - (v t i).re) * ker (X j - X i) ∧
      (pull₁ (q t j - q t i) (v t j - v t i)).im
        = ((v t j).im - (v t i).im) * ker (X j - X i) := fun j ↦ by
    rw [h.position, h.position, ← ofReal_sub]
    refine pull₁_real _ ?_
    rcases eq_or_ne j i with rfl | hij
    · right; simp
    · left; exact sub_ne_zero.2 fun e ↦ hij (h.injective e)
  simp only [jerk, Complex.re_sum, Complex.im_sum, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    key, jerkRe, jerkIm, and_self]

lemma snap_parts (i : B) :
    (snap m (q t) (v t) (a t) i).re
      = snapRe m X (fun i ↦ (v t i).re) (fun i ↦ (v t i).im) (lineForce m X) i ∧
    (snap m (q t) (v t) (a t) i).im
      = snapIm m X (fun i ↦ (v t i).re) (fun i ↦ (v t i).im) i := by
  have key : ∀ j, (pull₂ (q t j - q t i) (v t j - v t i) (a t j - a t i)).re
        = (-2 * (lineForce m X j - lineForce m X i) + (6 * ((v t j).re - (v t i).re) ^ 2
          - 3 * ((v t j).im - (v t i).im) ^ 2) / (X j - X i)) * ker (X j - X i) ∧
      (pull₂ (q t j - q t i) (v t j - v t i) (a t j - a t i)).im
        = -6 * ((v t j).re - (v t i).re) * ((v t j).im - (v t i).im) / (X j - X i)
          * ker (X j - X i) := fun j ↦ by
    rw [h.position, h.position, h.force, h.force, ← ofReal_sub, ← ofReal_sub]
    refine pull₂_real _ _ ?_
    rcases eq_or_ne j i with rfl | hij
    · right; simp
    · left; exact sub_ne_zero.2 fun e ↦ hij (h.injective e)
  simp only [snap, Complex.re_sum, Complex.im_sum, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    key, snapRe, snapIm, and_self]

/-- The four derivatives of collinearity at the crossing. -/
lemma triples {i j n : B} (hi : i ≠ o) (hj : j ≠ o) (hn : n ≠ o) :
    let α := fun i ↦ (v t i).re
    let β := fun i ↦ (v t i).im
    let F := lineForce m X
    let κ := jerkRe m X α
    let τ := jerkIm m X β
    let σ := snapIm m X α β
    (X j - X i) * (β n - β i) - (β j - β i) * (X n - X i) = 0 ∧
    (α j - α i) * (β n - β i) - (β j - β i) * (α n - α i) = 0 ∧
    (X j - X i) * (τ n - τ i) - (τ j - τ i) * (X n - X i)
      + 3 * ((F j - F i) * (β n - β i) - (β j - β i) * (F n - F i)) = 0 ∧
    (X j - X i) * (σ n - σ i) - (σ j - σ i) * (X n - X i)
      + 4 * ((κ j - κ i) * (β n - β i) - (τ j - τ i) * (α n - α i))
      + 4 * ((α j - α i) * (τ n - τ i) - (β j - β i) * (κ n - κ i)) = 0 := by
  intro α β F κ τ σ
  let c : B → ℕ → ℝ → ℂ := fun l k r ↦ match k with
    | 0 => q r l
    | 1 => v r l
    | 2 => a r l
    | 3 => jerk m (q r) (v r) l
    | _ => snap m (q r) (v r) (a r) l
  have hc : ∀ l, ∀ k < 4, ∀ r ∈ s, HasDerivAt (c l k) (c l (k + 1) r) r := by
    intro l k hk r hr
    interval_cases k
    · exact h.solution.position r hr l
    · exact h.solution.velocity r hr l
    · exact h.solution.hasDerivAt_force hr l
    · exact h.solution.hasDerivAt_jerk hr l
  have key := area_derivatives h.solution.domain (f := fun k r ↦ c j k r - c i k r)
    (g := fun k r ↦ c n k r - c i k r) (fun k hk r hr ↦ (hc j k hk r hr).sub (hc i k hk r hr))
    (fun k hk r hr ↦ (hc n k hk r hr).sub (hc i k hk r hr))
    (fun r hr ↦ h.line r hr i j n hi hj hn) h.mem
  have q0 : ∀ l, c l 0 t = X l := h.position
  have r1 : ∀ l, (c l 1 t).re = α l := fun l ↦ rfl
  have i1 : ∀ l, (c l 1 t).im = β l := fun l ↦ rfl
  have a2 : ∀ l, c l 2 t = F l := h.force
  have r3 : ∀ l, (c l 3 t).re = κ l := fun l ↦ (h.jerk_parts l).1
  have i3 : ∀ l, (c l 3 t).im = τ l := fun l ↦ (h.jerk_parts l).2
  have i4 : ∀ l, (c l 4 t).im = σ l := fun l ↦ (h.snap_parts l).2
  obtain ⟨k1, k2, k3, k4⟩ := key
  simp only [q0, a2] at k1 k2 k3 k4
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, r1, i1, r3, i3, i4,
    Complex.re_ofNat, Complex.im_ofNat] at k1 k2 k3 k4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end RealCrossing

end Saari
