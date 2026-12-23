/-
Injectivity of a ↦ a(i+j+k)ā on primitive images (the fibre lemma used for the distinct-pair
counts of the averaged theorems; repair by Codex, 2026-12-23).

Statement: if Lipschitz quaternions a, a' have the same norm m > 0 and the same image
X = a v ā = a' v ā' with gcd(X₁, X₂, X₃) = 1, then a' = a or a' = −a.

Proof (as in the paper): s = ā a' commutes with v, so s = α + βv; then
m·(a' ā) = α m + β X, so m | β·Xᵢ for each i, hence m | β by primitivity; and
α² + 3β² = N(s) = m², which forces β = 0, α = ±m, and a' = ±a.
-/
import Mathlib

namespace CatalanSquares

open Quaternion

/-- v = i + j + k. -/
def vq : ℍ[ℤ] := ⟨0, 1, 1, 1⟩

/-- A quaternion commuting with v = i + j + k has equal imaginary parts. -/
lemma imag_eq_of_comm {s : ℍ[ℤ]} (h : vq * s = s * vq) : s.imI = s.imJ ∧ s.imJ = s.imK := by
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  simp [vq] at h1 h2
  constructor <;> linarith

/-- Cancel a nonzero integer scalar in ℍ[ℤ]. -/
lemma cancel_coe {m : ℤ} (hm : m ≠ 0) {p q : ℍ[ℤ]} (h : (Quaternion.coe m) * p = (Quaternion.coe m) * q) :
    p = q := by
  rw [coe_mul_eq_smul, coe_mul_eq_smul] at h
  ext
  · have := congrArg QuaternionAlgebra.re h; simp at this; exact this.resolve_right hm
  · have := congrArg QuaternionAlgebra.imI h; simp at this; exact this.resolve_right hm
  · have := congrArg QuaternionAlgebra.imJ h; simp at this; exact this.resolve_right hm
  · have := congrArg QuaternionAlgebra.imK h; simp at this; exact this.resolve_right hm

/-- The fibre lemma. Primitivity is stated by Bézout. -/
theorem fibre_injective (a a' : ℍ[ℤ]) (m : ℤ) (hm : 0 < m)
    (ha : normSq a = m) (ha' : normSq a' = m)
    (hX : a * vq * star a = a' * vq * star a')
    (hprim : ∃ u₁ u₂ u₃ : ℤ, u₁ * (a * vq * star a).imI + u₂ * (a * vq * star a).imJ +
      u₃ * (a * vq * star a).imK = 1) :
    a' = a ∨ a' = -a := by
  have hm0 : m ≠ 0 := hm.ne'
  set s := star a * a' with hs
  -- Step 1: s commutes with v.
  have hsa : star a * a = (Quaternion.coe m) := by rw [star_mul_self, ha]
  have hsa' : star a' * a' = (Quaternion.coe m) := by rw [star_mul_self, ha']
  have hcomm : vq * s = s * vq := by
    apply cancel_coe hm0
    calc (Quaternion.coe m) * (vq * s) = star a * (a * vq * star a) * a' := by
          rw [hs, ← hsa]; noncomm_ring
      _ = star a * (a' * vq * star a') * a' := by rw [hX]
      _ = s * vq * (star a' * a') := by rw [hs]; noncomm_ring
      _ = (Quaternion.coe m) * (s * vq) := by rw [hsa', ← coe_commutes]
  obtain ⟨hIJ, hJK⟩ := imag_eq_of_comm hcomm
  set α := s.re
  set β := s.imI
  have hs_eq : s = (Quaternion.coe α) + β • vq := by
    ext <;> simp [vq, α, β, hIJ, hJK]
  -- Step 2: N(s) = m², i.e. α² + 3β² = m².
  have hN : α ^ 2 + 3 * β ^ 2 = m ^ 2 := by
    have h1 : normSq s = m * m := by
      rw [hs, map_mul, normSq_star, ha, ha']
    rw [normSq_def'] at h1
    have e1 : s.imJ = β := hIJ.symm
    have e2 : s.imK = β := by rw [← hJK, ← hIJ]
    rw [e1, e2] at h1
    nlinarith [h1]
  -- Step 3: m · (a' ā) = α m + β X.
  set X := a * vq * star a with hXdef
  have hmain : (Quaternion.coe m) * (a' * star a) = Quaternion.coe (α * m) + β • X := by
    have has : a * s = (Quaternion.coe m) * a' := by
      rw [hs, ← mul_assoc, self_mul_star, ha]
    calc (Quaternion.coe m) * (a' * star a) = (Quaternion.coe m) * a' * star a := by rw [mul_assoc]
      _ = a * s * star a := by rw [has]
      _ = a * ((Quaternion.coe α) + β • vq) * star a := by rw [← hs_eq]
      _ = (Quaternion.coe α) * (a * star a) + β • X := by
          rw [hXdef, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← coe_commutes, mul_assoc]
      _ = Quaternion.coe (α * m) + β • X := by rw [self_mul_star, ha, ← coe_mul]
  -- So m divides β·Xᵢ.
  have hdiv : ∀ c : ℤ, (c = X.imI ∨ c = X.imJ ∨ c = X.imK) → m ∣ β * c := by
    rintro c (rfl | rfl | rfl)
    · have := congrArg QuaternionAlgebra.imI hmain
      simp [coe_mul_eq_smul] at this
      exact ⟨_, this.symm⟩
    · have := congrArg QuaternionAlgebra.imJ hmain
      simp [coe_mul_eq_smul] at this
      exact ⟨_, this.symm⟩
    · have := congrArg QuaternionAlgebra.imK hmain
      simp [coe_mul_eq_smul] at this
      exact ⟨_, this.symm⟩
  -- Step 4: primitivity gives m | β, hence β = 0.
  obtain ⟨u₁, u₂, u₃, hu⟩ := hprim
  have hmβ : m ∣ β := by
    have e : β = u₁ * (β * X.imI) + u₂ * (β * X.imJ) + u₃ * (β * X.imK) := by
      linear_combination (-β) * hu
    rw [e]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hdiv _ (Or.inl rfl)) _)
      (dvd_mul_of_dvd_right (hdiv _ (Or.inr (Or.inl rfl))) _))
      (dvd_mul_of_dvd_right (hdiv _ (Or.inr (Or.inr rfl))) _)
  obtain ⟨k, hk⟩ := hmβ
  have hk0 : k = 0 := by
    by_contra hk0
    have : 1 ≤ k ^ 2 := by
      have : 0 < k ^ 2 := by positivity
      omega
    rw [hk] at hN
    nlinarith [sq_nonneg α, sq_nonneg m]
  have hβ0 : β = 0 := by rw [hk, hk0, mul_zero]
  have hα : α = m ∨ α = -m := by
    have : α ^ 2 = m ^ 2 := by rw [hβ0] at hN; linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp this)
  -- Step 5: a s = m a' with s = ±m gives a' = ±a.
  have has : a * s = (Quaternion.coe m) * a' := by
    rw [hs, ← mul_assoc, self_mul_star, ha]
  rw [hs_eq, hβ0, zero_smul, add_zero] at has
  rcases hα with h | h
  · left
    apply cancel_coe hm0
    rw [← has, h, coe_commutes]
  · right
    apply cancel_coe hm0
    rw [h] at has
    rw [mul_neg, ← has, coe_neg, mul_neg, coe_commutes]

end CatalanSquares
