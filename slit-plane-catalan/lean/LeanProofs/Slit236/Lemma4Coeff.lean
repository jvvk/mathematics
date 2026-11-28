import LeanProofs.Slit236.Lemma4Rec

/-!
# Stanley's Problems 236–237: Lemma 4(i), coefficientwise

Atoms have a size `size a ≥ 1`, an increment and a sign. With the weight `sgn · X^size`, `W(N)` is the signed number
of words of size `N` with partial increments `≥ 0` and increment `0`, and `cw m` is the cyclic weight `c(m, 0)`:
`∑ sgn(w)/k(w)` over words of size `m`, increment `0` and `k(w) ≥ 1` atoms.

`lemma4i`: **`N W(N) = ∑_{m=1}^{N} m c(m,0) W(N-m)`**, so the cyclic weights determine the word counts
(`W_eq_of_cw_eq`): two classes of atoms with equal cyclic weights have equally many words of each size.
-/

namespace Slit236

open Finset Polynomial

variable {A : Type*} [Fintype A] [DecidableEq A] (incA : A → ℤ) (size : A → ℕ) (sg : A → ℚ)

/-- The size-graded weight of an atom. -/
noncomputable def wPoly (a : A) : ℚ[X] := C (sg a) * X ^ size a

lemma wW_wPoly (u : List A) :
    wW (wPoly size sg) u = C (u.map sg).prod * X ^ (u.map size).sum := by
  induction u with
  | nil => simp [wW]
  | cons a u ih =>
    simp only [wW, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [ih, wPoly, C_mul, pow_add]; ring

variable {size} (hsize : ∀ a, 1 ≤ size a)

include hsize in
lemma length_le_size (u : List A) : u.length ≤ (u.map size).sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := hsize a; omega

include hsize in
lemma coeff_wW_eq_zero {u : List A} {n : ℕ} (h : n < u.length) : (wW (wPoly size sg) u).coeff n = 0 := by
  rw [wW_wPoly, coeff_C_mul, coeff_X_pow, if_neg (by have := length_le_size hsize u; omega), mul_zero]

include hsize in
lemma coeff_WK_eq_zero {K n : ℕ} (h : n < K) : (WK incA (wPoly size sg) K).coeff n = 0 := by
  classical
  rw [WK, finsetSum_coeff]
  exact Finset.sum_eq_zero fun u hu => coeff_wW_eq_zero sg hsize (by
    rw [(mem_AW.1 (Finset.mem_filter.1 hu).1)]; exact h)

include hsize in
lemma coeff_E0_eq_zero {k n : ℕ} (h : n < k) : (E0 incA (wPoly size sg) k).coeff n = 0 := by
  rw [E0, Ek, finsetSum_coeff]
  exact Finset.sum_eq_zero fun u hu => coeff_wW_eq_zero sg hsize (by
    rw [(mem_AW.1 (Finset.mem_filter.1 hu).1)]; exact h)

/-! ### Size marking -/

/-- `X d/dX`: marks one unit of size. -/
noncomputable def Dsz : ℚ[X] →ₗ[ℚ] ℚ[X] := (LinearMap.mulLeft ℚ (X : ℚ[X])) ∘ₗ derivative

lemma Dsz_apply (p : ℚ[X]) : Dsz p = X * derivative p := rfl

lemma Dsz_mul (a b : ℚ[X]) : Dsz (a * b) = a * Dsz b + b * Dsz a := by
  simp only [Dsz_apply, derivative_mul]; ring

lemma coeff_Dsz (p : ℚ[X]) (n : ℕ) : (Dsz p).coeff n = n * p.coeff n := by
  rw [Dsz_apply]
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- A product of two polynomials vanishing below degrees `k` and `l` vanishes below `k + l`. -/
lemma coeff_mul_eq_zero_of_low {p q : ℚ[X]} {k l n : ℕ} (hp : ∀ i < k, p.coeff i = 0) (hq : ∀ j < l, q.coeff j = 0)
    (hn : n < k + l) : (p * q).coeff n = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : x.1 < k
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

/-! ### The recursion -/

variable (size)

/-- The signed number of balanced words of size `N`. -/
noncomputable def Wc (N : ℕ) : ℚ := ∑ K ∈ range (N + 1), (WK incA (wPoly size sg) K).coeff N

/-- The cyclic weight `c(m, 0)`. -/
noncomputable def cw (m : ℕ) : ℚ := ∑ k ∈ range (m + 1), (k : ℚ)⁻¹ * (E0 incA (wPoly size sg) k).coeff m

variable {size}

lemma WK_zero : WK incA (wPoly size sg) 0 = 1 := by
  classical
  have : (AW A 0).filter (Bal incA) = {[]} := by
    ext u; simp only [Finset.mem_filter, mem_AW, List.length_eq_zero_iff, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, bal_nil⟩
  rw [WK]; convert Finset.sum_singleton (fun u => wW (wPoly size sg) u) ([] : List A) using 2
  · simp [wW]

lemma WK_rec_smul (K : ℕ) : ((K + 1 : ℕ) : ℚ) • WK incA (wPoly size sg) (K + 1) =
    ∑ j ∈ range (K + 1), E0 incA (wPoly size sg) (j + 1) * WK incA (wPoly size sg) (K - j) := by
  rw [← WK_rec, smul_eq_C_mul, map_natCast]

/-- Marking a unit of size on the word counts. -/
lemma D_WK (K : ℕ) : Dsz (WK incA (wPoly size sg) K) = ∑ i ∈ range K,
    (((i + 1 : ℕ) : ℚ)⁻¹ • Dsz (E0 incA (wPoly size sg) (i + 1))) * WK incA (wPoly size sg) (K - 1 - i) :=
  D_psi Dsz Dsz_mul (fun K => WK incA (wPoly size sg) K) (fun k => E0 incA (wPoly size sg) k)
    (WK_zero incA sg) (WK_rec_smul incA sg) K

include hsize in
/-- **Lemma 4(i)**, recursive form: `N W(N) = ∑_{m=1}^{N} m c(m,0) W(N-m)`. -/
theorem lemma4i (N : ℕ) : (N : ℚ) * Wc incA size sg N =
    ∑ m ∈ range N, ((m + 1 : ℕ) : ℚ) * cw incA size sg (m + 1) * Wc incA size sg (N - 1 - m) := by
  set ψ := fun K => WK incA (wPoly size sg) K
  set E := fun k => E0 incA (wPoly size sg) k
  have vE : ∀ k a, a < k → (E k).coeff a = 0 := fun k a h => coeff_E0_eq_zero incA sg hsize h
  have vW : ∀ K b, b < K → (ψ K).coeff b = 0 := fun K b h => coeff_WK_eq_zero incA sg hsize h
  -- the common triple sum
  set h : ℕ → ℕ → ℚ := fun k K' => ∑ a ∈ range (N + 1),
    (k : ℚ)⁻¹ * ((a : ℚ) * (E k).coeff a) * (ψ K').coeff (N - a)
  have hvan : ∀ k K', N < k + K' → h k K' = 0 := by
    intro k K' hkK
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    by_cases hka : a < k
    · rw [vE k a hka]; ring
    · rw [vW K' (N - a) (by omega)]; ring
  have hterm : ∀ k K' : ℕ, (((k : ℚ)⁻¹ • Dsz (E k)) * ψ K').coeff N = h k K' := by
    intro k K'
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_smul, coeff_Dsz, smul_eq_mul]
  -- left side
  have hL : (N : ℚ) * Wc incA size sg N = ∑ k ∈ range (N + 1), ∑ K' ∈ range (N + 1), h k K' := by
    rw [Wc, Finset.mul_sum]
    have e1 : ∀ K ∈ range (N + 1), (N : ℚ) * (ψ K).coeff N = ∑ i ∈ range K, h (i + 1) (K - 1 - i) := by
      intro K _
      rw [← coeff_Dsz, D_WK incA sg K, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hterm (i + 1) (K - 1 - i)
      push_cast at this ⊢
      exact this
    rw [Finset.sum_congr rfl e1]
    rw [Finset.sum_comm' (t' := range (N + 1)) (s' := fun i => Finset.Ico (i + 1) (N + 1))]
    · have h0 : ∑ K' ∈ range (N + 1), h 0 K' = 0 := Finset.sum_eq_zero fun K' _ =>
        Finset.sum_eq_zero fun a _ => by simp
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero,
        Finset.sum_range_succ' (fun k => ∑ K' ∈ range (N + 1), h k K'), h0, add_zero]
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
  have hR : ∑ m ∈ range N, ((m + 1 : ℕ) : ℚ) * cw incA size sg (m + 1) * Wc incA size sg (N - 1 - m) =
      ∑ k ∈ range (N + 1), ∑ K' ∈ range (N + 1), h k K' := by
    have e2 : ∑ m ∈ range N, ((m + 1 : ℕ) : ℚ) * cw incA size sg (m + 1) * Wc incA size sg (N - 1 - m) =
        ∑ a ∈ range (N + 1), ∑ k ∈ range (N + 1), ∑ K' ∈ range (N + 1),
          (k : ℚ)⁻¹ * ((a : ℚ) * (E k).coeff a) * (ψ K').coeff (N - a) := by
      rw [Finset.sum_range_succ' (fun a => ∑ k ∈ range (N + 1), ∑ K' ∈ range (N + 1),
          (k : ℚ)⁻¹ * ((a : ℚ) * (E k).coeff a) * (ψ K').coeff (N - a))]
      simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [cw, Wc, show N - 1 - m = N - (m + 1) by omega]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (show m + 1 + 1 ≤ N + 1 by omega))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_subset (Finset.range_subset_range.2 (show N - (m + 1) + 1 ≤ N + 1 by omega))]
        · refine Finset.sum_congr rfl fun K' _ => ?_; ring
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

include hsize in
/-- **Equal cyclic weights give equal word counts.** -/
theorem W_eq_of_cw_eq {B : Type*} [Fintype B] [DecidableEq B] (incB : B → ℤ) {sizeB : B → ℕ} (sgB : B → ℚ)
    (hsizeB : ∀ b, 1 ≤ sizeB b) (N : ℕ) (hc : ∀ m ≤ N, cw incA size sg m = cw incB sizeB sgB m) :
    Wc incA size sg N = Wc incB sizeB sgB N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases N with _ | N
  · simp [Wc, WK_zero]
  · have hA := lemma4i incA sg hsize (N + 1)
    have hB := lemma4i incB sgB hsizeB (N + 1)
    have hrhs : ∑ m ∈ range (N + 1), ((m + 1 : ℕ) : ℚ) * cw incA size sg (m + 1) * Wc incA size sg (N + 1 - 1 - m) =
        ∑ m ∈ range (N + 1), ((m + 1 : ℕ) : ℚ) * cw incB sizeB sgB (m + 1) * Wc incB sizeB sgB (N + 1 - 1 - m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [hc (m + 1) (by omega), ih (N + 1 - 1 - m) (by omega) fun m' hm'' => hc m' (by omega)]
    rw [← hA, ← hB] at hrhs
    have hne : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne hrhs

end Slit236
