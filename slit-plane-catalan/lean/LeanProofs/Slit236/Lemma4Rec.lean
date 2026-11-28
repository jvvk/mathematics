import LeanProofs.Slit236.Lemma4i

/-!
# Stanley's Problems 236–237: Lemma 4 in recursive form

The labelled count gives `(K+1) W_{K+1} = ∑_{j ≤ K} E_{j+1} W_{K-j}` (`WK_rec`): pick the cycle holding the largest
label. Marking a unit of size instead is a derivation `D`; applying it gives
`D W_K = ∑_{i < K} (D E_{i+1} / (i+1)) W_{K-1-i}` (`D_psi`). With `D = X d/dX` on the size-generating polynomials this
is `N W(N) = ∑_m m c(m) W(N-m)`, the recursive form of the note's counting formula (Lemma 4): the cyclic weights `c`
determine the signed word counts `W`.
-/

namespace Slit236

open Finset

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] (D : R →ₗ[ℚ] R) (hD : ∀ a b, D (a * b) = a * D b + b * D a)
  (ψ E : ℕ → R) (h0 : ψ 0 = 1)
  (hrec : ∀ K : ℕ, ((K + 1 : ℕ) : ℚ) • ψ (K + 1) = ∑ j ∈ range (K + 1), E (j + 1) * ψ (K - j))

include hrec in
lemma hrec' (n : ℕ) : ((n : ℕ) : ℚ) • ψ n = ∑ j ∈ range n, E (j + 1) * ψ (n - 1 - j) := by
  rcases n with _ | n
  · simp
  · rw [hrec n]; refine Finset.sum_congr rfl fun j _ => ?_; congr 2

include hD h0 hrec in
/-- **Marking a unit of size**: the derivation of the word counts. -/
theorem D_psi : ∀ K, D (ψ K) = ∑ i ∈ range K, (((i + 1 : ℕ) : ℚ)⁻¹ • D (E (i + 1))) * ψ (K - 1 - i) := by
  have hD1 : D 1 = 0 := by
    have := hD 1 1; simp only [one_mul, mul_one] at this
    have h2 : D 1 + D 1 = D 1 := this.symm
    simpa using h2
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  rcases K with _ | K
  · simp [h0, hD1]
  · -- multiply both sides by `K + 1`
    have hc : ((K + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply (smul_right_injective R hc)
    simp only
    -- left side: differentiate the recursion
    have hL : ((K + 1 : ℕ) : ℚ) • D (ψ (K + 1)) =
        ∑ j ∈ range (K + 1), ψ (K - j) * D (E (j + 1)) +
          ∑ j ∈ range (K + 1), E (j + 1) * ∑ i ∈ range (K - j),
            (((i + 1 : ℕ) : ℚ)⁻¹ • D (E (i + 1))) * ψ (K - j - 1 - i) := by
      rw [← D.map_smul, hrec K, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hD, ih (K - j) (by have := Finset.mem_range.1 hj; omega)]; ring
    -- right side: split `K + 1 = (i + 1) + (K - i)`
    have hR : ((K + 1 : ℕ) : ℚ) • ∑ i ∈ range (K + 1), (((i + 1 : ℕ) : ℚ)⁻¹ • D (E (i + 1))) * ψ (K + 1 - 1 - i) =
        ∑ i ∈ range (K + 1), D (E (i + 1)) * ψ (K - i) +
          ∑ i ∈ range (K + 1), (((i + 1 : ℕ) : ℚ)⁻¹ • D (E (i + 1))) *
            ∑ j ∈ range (K - i), E (j + 1) * ψ (K - i - 1 - j) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [← hrec' ψ E hrec (K - i), show K + 1 - 1 - i = K - i by omega]
      have hsplit : ((K + 1 : ℕ) : ℚ) = ((i + 1 : ℕ) : ℚ) + ((K - i : ℕ) : ℚ) := by
        push_cast [Nat.cast_sub (show i ≤ K by omega)]; ring
      rw [hsplit, add_smul, smul_mul_assoc, smul_mul_assoc, smul_smul,
        mul_inv_cancel₀ (show ((i + 1 : ℕ) : ℚ) ≠ 0 by positivity), one_smul, mul_smul_comm]
      rw [smul_comm]
    rw [hL, hR]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · -- the double sums are the same, over `i + j < K`
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm' (t' := range (K + 1)) (s' := fun j => range (K - j))]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show K - j - 1 - i = K - i - 1 - j by omega]; ring
      · intro j i
        simp only [Finset.mem_range]
        omega

end Algebra

section Words

variable {A : Type*} [Fintype A] [DecidableEq A] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
  (incA : A → ℤ) (wa : A → R)

/-- **The cycle holding the largest label**: `(K+1) W_{K+1} = ∑_{j ≤ K} E_{j+1} W_{K-j}`. -/
theorem WK_rec (K : ℕ) : ((K + 1 : ℕ) : R) * WK incA wa (K + 1) =
    ∑ j ∈ range (K + 1), E0 incA wa (j + 1) * WK incA wa (K - j) := by
  have hK : (K.factorial : R) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
  apply mul_left_cancel₀ hK
  have h1 := factorial_WK (incA := incA) (wa := wa) (K + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc] at h1
  rw [← mul_assoc, mul_comm (K.factorial : R), mul_assoc, h1, Phi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [← factorial_WK (incA := incA) (wa := wa) (K - k), E0]
  have e : (K.choose k : R) * (k.factorial : R) * ((K - k).factorial : R) = (K.factorial : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial (by omega)]
  calc (K.choose k : R) * (k.factorial : R) * Ek (wW wa) (fun u => inc incA u = 0) (k + 1) *
        (((K - k).factorial : R) * WK incA wa (K - k))
      = ((K.choose k : R) * (k.factorial : R) * ((K - k).factorial : R)) *
          (Ek (wW wa) (fun u => inc incA u = 0) (k + 1) * WK incA wa (K - k)) := by ring
    _ = _ := by rw [e]

end Words

end Slit236
