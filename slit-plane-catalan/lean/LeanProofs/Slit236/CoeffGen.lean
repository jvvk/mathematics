import LeanProofs.Slit236.Lemma4Rec

/-!
# Stanley's Problems 236–237: from the labelled recursion to the size recursion, over any coefficient algebra

`ψ K` and `E k` are polynomials in a size variable `X` with coefficients in a commutative `ℚ`-algebra `S` (for
Lemma 4(ii), `S` carries the increment as a second variable). Given the recursion from the cycle holding the largest
label and the vanishing of coefficients below the number of atoms, the size coefficients satisfy
`N W(N) = ∑_m m c(m) W(N-m)` (`coeff_rec`), where `W(N) = ∑_K [X^N] ψ K` and `c(m) = ∑_k (1/k) [X^m] E k`. So equal
cyclic weights give equal word counts (`Wg_eq_of_cg_eq`). The proof is that of Lemma 4(i) with `ℚ` replaced by `S`.
-/

namespace Slit236

open Finset Polynomial

section Gen

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- `X d/dX` on `S[X]`: marks one unit of size. -/
noncomputable def DszS : S[X] →ₗ[ℚ] S[X] :=
  (LinearMap.mulLeft ℚ (X : S[X])) ∘ₗ (derivative (R := S)).restrictScalars ℚ

lemma DszS_apply (p : S[X]) : DszS p = X * derivative p := rfl

lemma DszS_mul (a b : S[X]) : DszS (a * b) = a * DszS b + b * DszS a := by
  simp only [DszS_apply, derivative_mul]; ring

lemma coeff_DszS (p : S[X]) (n : ℕ) : (DszS p).coeff n = (n : S) * p.coeff n := by
  rw [DszS_apply]
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- The word counts by size. -/
noncomputable def Wg (ψ : ℕ → S[X]) (N : ℕ) : S := ∑ K ∈ range (N + 1), (ψ K).coeff N

/-- The cyclic weights by size. -/
noncomputable def cg (E : ℕ → S[X]) (m : ℕ) : S :=
  ∑ k ∈ range (m + 1), algebraMap ℚ S ((k : ℚ)⁻¹) * (E k).coeff m

variable (ψ E : ℕ → S[X]) (h0 : ψ 0 = 1)
  (hrec : ∀ K : ℕ, ((K + 1 : ℕ) : ℚ) • ψ (K + 1) = ∑ j ∈ range (K + 1), E (j + 1) * ψ (K - j))
  (vE : ∀ k a, a < k → (E k).coeff a = 0) (vW : ∀ K b, b < K → (ψ K).coeff b = 0)

include h0 hrec vE vW in
/-- **The size recursion**: `N W(N) = ∑_{m=1}^{N} m c(m) W(N-m)`. -/
theorem coeff_rec (N : ℕ) : (N : S) * Wg ψ N =
    ∑ m ∈ range N, ((m + 1 : ℕ) : S) * cg E (m + 1) * Wg ψ (N - 1 - m) := by
  set ι : ℕ → S := fun k => algebraMap ℚ S ((k : ℚ)⁻¹)
  set h : ℕ → ℕ → S := fun k K' => ∑ a ∈ range (N + 1), ι k * ((a : S) * (E k).coeff a) * (ψ K').coeff (N - a)
  have hvan : ∀ k K', N < k + K' → h k K' = 0 := by
    intro k K' hkK
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    by_cases hka : a < k
    · rw [vE k a hka]; ring
    · rw [vW K' (N - a) (by omega)]; ring
  have hterm : ∀ k K' : ℕ, (((k : ℚ)⁻¹ • DszS (E k)) * ψ K').coeff N = h k K' := by
    intro k K'
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_smul, coeff_DszS, Algebra.smul_def]
  have D_ψ := D_psi DszS DszS_mul ψ E h0 hrec
  -- left side
  have hL : (N : S) * Wg ψ N = ∑ k ∈ range (N + 1), ∑ K' ∈ range (N + 1), h k K' := by
    rw [Wg, Finset.mul_sum]
    have e1 : ∀ K ∈ range (N + 1), (N : S) * (ψ K).coeff N = ∑ i ∈ range K, h (i + 1) (K - 1 - i) := by
      intro K _
      rw [← coeff_DszS, D_ψ K, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hterm (i + 1) (K - 1 - i)
    rw [Finset.sum_congr rfl e1]
    rw [Finset.sum_comm' (t' := range (N + 1)) (s' := fun i => Finset.Ico (i + 1) (N + 1))]
    · have h0' : ∑ K' ∈ range (N + 1), h 0 K' = 0 := Finset.sum_eq_zero fun K' _ =>
        Finset.sum_eq_zero fun a _ => by simp [ι]
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero,
        Finset.sum_range_succ' (fun k => ∑ K' ∈ range (N + 1), h k K'), h0', add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_Ico_eq_sum_range]
      have hi' := Finset.mem_range.1 hi
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (show N + 1 - (i + 1) ≤ N + 1 by omega))]
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; omega
      · intro j _ hj
        rw [Finset.mem_range] at hj
        exact hvan _ _ (by omega)
    · intro K i
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega
  -- right side
  have hR : ∑ m ∈ range N, ((m + 1 : ℕ) : S) * cg E (m + 1) * Wg ψ (N - 1 - m) =
      ∑ k ∈ range (N + 1), ∑ K' ∈ range (N + 1), h k K' := by
    have e2 : ∑ m ∈ range N, ((m + 1 : ℕ) : S) * cg E (m + 1) * Wg ψ (N - 1 - m) =
        ∑ a ∈ range (N + 1), ∑ k ∈ range (N + 1), ∑ K' ∈ range (N + 1),
          ι k * ((a : S) * (E k).coeff a) * (ψ K').coeff (N - a) := by
      rw [Finset.sum_range_succ' (fun a => ∑ k ∈ range (N + 1), ∑ K' ∈ range (N + 1),
          ι k * ((a : S) * (E k).coeff a) * (ψ K').coeff (N - a))]
      simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [cg, Wg, show N - 1 - m = N - (m + 1) by omega]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (show m + 1 + 1 ≤ N + 1 by omega))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_subset (Finset.range_subset_range.2 (show N - (m + 1) + 1 ≤ N + 1 by omega))]
        · refine Finset.sum_congr rfl fun K' _ => ?_; simp only [ι]; ring
        · intro K' _ hK'
          rw [Finset.mem_range] at hK'
          rw [vW K' (N - (m + 1)) (by omega)]; ring
      · intro k _ hk
        rw [Finset.mem_range] at hk
        refine Finset.sum_eq_zero fun K' _ => ?_
        rw [vE k (m + 1) (by omega)]; ring
    rw [e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
  rw [hL, hR]

variable {ψ E}

include h0 hrec vE vW in
/-- **Equal cyclic weights give equal word counts**, over any coefficient algebra. -/
theorem Wg_eq_of_cg_eq (ψ' E' : ℕ → S[X]) (h0' : ψ' 0 = 1)
    (hrec' : ∀ K : ℕ, ((K + 1 : ℕ) : ℚ) • ψ' (K + 1) = ∑ j ∈ range (K + 1), E' (j + 1) * ψ' (K - j))
    (vE' : ∀ k a, a < k → (E' k).coeff a = 0) (vW' : ∀ K b, b < K → (ψ' K).coeff b = 0)
    (N : ℕ) (hc : ∀ m ≤ N, cg E m = cg E' m) : Wg ψ N = Wg ψ' N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases N with _ | N
  · simp [Wg, h0, h0']
  · have hA := coeff_rec ψ E h0 hrec vE vW (N + 1)
    have hB := coeff_rec ψ' E' h0' hrec' vE' vW' (N + 1)
    have hrhs : ∑ m ∈ range (N + 1), ((m + 1 : ℕ) : S) * cg E (m + 1) * Wg ψ (N + 1 - 1 - m) =
        ∑ m ∈ range (N + 1), ((m + 1 : ℕ) : S) * cg E' (m + 1) * Wg ψ' (N + 1 - 1 - m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [hc (m + 1) (by omega), ih (N + 1 - 1 - m) (by omega) fun m' hm'' => hc m' (by omega)]
    rw [← hA, ← hB] at hrhs
    have hu : IsUnit (((N + 1 : ℕ) : ℕ) : S) := by
      rw [← map_natCast (algebraMap ℚ S)]
      exact (isUnit_iff_ne_zero.2 (by positivity : ((N + 1 : ℕ) : ℚ) ≠ 0)).map _
    exact hu.mul_left_cancel hrhs

end Gen

end Slit236
