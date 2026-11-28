import LeanProofs.Slit236.Lemma4iiCoeff

/-!
# Stanley's Problems 236–237: Lemma 4(ii) at total increment `1` and `2`

From the size recursion of Lemma 4(ii) (`coeff_rec` for the weight `sgn · Y^(inc + M·size) · X^size`), read at the
power of `Y` of total increment `D` (`pos_rec`). Words with positive partial increments have increment `> 0` unless
empty (`posCount_neg`, `posCount_zero`). Hence a positive word of increment `1` is one cycle (`pos_one`:
`W(N,1) = c(N,1)`), and one of increment `2` is a single cycle of increment `2` or two cycles of increment `1`
(**`pos_two`**: `W(N,2) = c(N,2) + ½ ∑_j c(j,1) c(N-j,1)`), as the note uses for 236(d).
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset Polynomial

variable {A : Type*} [Fintype A] [DecidableEq A] {incA : A → ℤ} {size : A → ℕ} (sg : A → ℚ) {M : ℕ}
  (hM : ∀ a, 0 ≤ incA a + M * size a) (hsize : ∀ a, 1 ≤ size a)

lemma inc_pos_of_posA {u : List A} (hu : PosA incA u) (hne : u ≠ []) : 0 < inc incA u := by
  have := hu u.length (List.length_pos_of_ne_nil hne) le_rfl
  rwa [List.take_length] at this

open Classical in
lemma posCount_neg (K : ℕ) {D : ℤ} (hD : D < 0) : posCount incA size sg K D = 0 := by
  rw [posCount]
  refine Finset.sum_eq_zero fun K' _ => Finset.sum_eq_zero fun u hu => if_neg ?_
  rintro ⟨-, hi⟩
  have hpa := (Finset.mem_filter.1 hu).2
  by_cases hne : u = []
  · subst hne; simp [inc] at hi; omega
  · have := inc_pos_of_posA hpa hne; omega

include hsize in
open Classical in
lemma posCount_zero (K : ℕ) : posCount incA size sg K 0 = if K = 0 then 1 else 0 := by
  rw [posCount]
  have h : ∀ K' ∈ range (K + 1), ∑ u ∈ (AW A K').filter (PosA incA),
      (if sz size u = K ∧ inc incA u = 0 then sgw sg u else 0) = if K' = 0 ∧ K = 0 then 1 else 0 := by
    intro K' _
    rcases Nat.eq_zero_or_pos K' with rfl | hK'
    · have : (AW A 0).filter (PosA incA) = {[]} := by
        ext u; simp only [Finset.mem_filter, mem_AW, List.length_eq_zero_iff, Finset.mem_singleton]
        exact ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, fun i hi hl => by simp at hl; omega⟩⟩
      rw [this, Finset.sum_singleton]
      by_cases hK : K = 0 <;> simp [hK, sz, sgw, inc, eq_comm]
    · rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun u hu => if_neg ?_
      rintro ⟨-, hi⟩
      obtain ⟨hl, hpa⟩ := Finset.mem_filter.1 hu
      have hne : u ≠ [] := by rintro rfl; simp [mem_AW] at hl; omega
      have := inc_pos_of_posA hpa hne; omega
  rw [Finset.sum_congr rfl h]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [if_neg (by omega)]; exact Finset.sum_eq_zero fun K' _ => if_neg (by omega)

include hM hsize in
/-- **The size recursion of Lemma 4(ii), read at increment `D`.** -/
theorem pos_rec (N : ℕ) (D : ℤ) (hD : 0 ≤ D + M * N) :
    (N : ℚ) * posCount incA size sg N D =
      ∑ m ∈ range N, ((m + 1 : ℕ) : ℚ) * ∑ e1 ∈ range ((D + M * N).toNat + 1),
        (if 0 < (e1 : ℤ) - M * (m + 1 : ℕ) then cyc incA size sg (m + 1) ((e1 : ℤ) - M * (m + 1 : ℕ)) else 0) *
          posCount incA size sg (N - 1 - m) (((D + M * N).toNat - e1 : ℕ) - M * (N - 1 - m : ℕ)) := by
  set e := (D + M * N).toNat
  have key := coeff_rec (WK2 incA (w2 incA size sg M)) (E2 incA (w2 incA size sg M)) (WK2_zero incA size sg M)
    (WK2_rec_smul incA size sg M) (vE2 sg hsize) (vW2 sg hsize) N
  have hc := congrArg (fun p => Polynomial.coeff p e) key
  rw [posCount_eq sg hM, if_pos hD]
  rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul] at hc
  rw [hc, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_assoc, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (cg (E2 incA (w2 incA size sg M)) (m + 1)).coeff i *
      (Wg (WK2 incA (w2 incA size sg M)) (N - 1 - m)).coeff j)]
  congr 1
  refine Finset.sum_congr rfl fun e1 he1 => ?_
  rw [posCount_eq sg hM (N - 1 - m), sub_add_cancel, if_pos (show (0 : ℤ) ≤ ((e - e1 : ℕ) : ℤ) by positivity),
    Int.toNat_natCast, cg_coeff sg hM]

variable {sg}

include hsize in
/-- The size recursion with `M = 1`, by the increment `d + 1` of the cycle holding the marked unit. -/
theorem pos_rec1 (hM : ∀ a, 0 ≤ incA a + (1 : ℕ) * size a) (N D : ℕ) :
    (N : ℚ) * posCount incA size sg N D =
      ∑ m ∈ range N, ((m + 1 : ℕ) : ℚ) * ∑ d ∈ range D,
        cyc incA size sg (m + 1) ((d : ℤ) + 1) * posCount incA size sg (N - 1 - m) ((D : ℤ) - 1 - d) := by
  rw [pos_rec sg hM hsize N D (by positivity)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  congr 1
  have he : ((D : ℤ) + (1 : ℕ) * N).toNat = D + N := by push_cast; omega
  rw [he]
  set f := fun e1 : ℕ => (if 0 < (e1 : ℤ) - ((1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) then
      cyc incA size sg (m + 1) ((e1 : ℤ) - ((1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) else 0) *
      posCount incA size sg (N - 1 - m) (((D + N - e1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * ((N - 1 - m : ℕ) : ℤ))
  show ∑ e1 ∈ range (D + N + 1), f e1 = _
  rw [← Finset.sum_range_add_sum_Ico _ (show m + 2 ≤ D + N + 1 by omega),
    Finset.sum_eq_zero (s := range (m + 2)) fun e1 he1 => by
      rw [Finset.mem_range] at he1
      simp only [f]; rw [if_neg (by push_cast; omega), zero_mul], zero_add, Finset.sum_Ico_eq_sum_range]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show D ≤ D + N + 1 - (m + 2) by omega))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_range] at hd
    simp only [f]
    rw [if_pos (by push_cast; omega)]
    congr 2
    · push_cast; ring
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  · intro d hd hnd
    rw [Finset.mem_range] at hd hnd
    simp only [f]
    rw [posCount_neg _ _ (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; omega), mul_zero]

lemma cyc_zero_size (d : ℤ) : cyc incA size sg 0 d = 0 := by simp [cyc]

include hsize in
/-- **Increment `1`: one cycle**, `W(N, 1) = c(N, 1)`. -/
theorem pos_one (hM : ∀ a, 0 ≤ incA a + (1 : ℕ) * size a) (N : ℕ) :
    posCount incA size sg N 1 = cyc incA size sg N 1 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [cyc_zero_size, posCount]; simp only [zero_add, Finset.sum_range_one]
    refine Finset.sum_eq_zero fun u hu => if_neg ?_
    rintro ⟨-, hi⟩
    rw [Finset.mem_filter, mem_AW, List.length_eq_zero_iff] at hu
    rw [hu.1] at hi; simp [inc] at hi
  have h := pos_rec1 (sg := sg) hsize hM N 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_one, sub_self, sub_zero] at h
  rw [Finset.sum_congr rfl fun m _ => by rw [posCount_zero sg hsize]] at h
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_eq_single (N - 1) (fun b hb hne => if_neg (by rw [Finset.mem_range] at hb; omega))
    (fun hn => absurd (Finset.mem_range.2 (by omega)) hn), if_pos (by omega), show N - 1 + 1 = N by omega] at h
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  exact mul_left_cancel₀ hN' (by rw [h])

include hsize in
/-- **Increment `2`: one cycle of increment `2` or two of increment `1`.** -/
theorem pos_two (hM : ∀ a, 0 ≤ incA a + (1 : ℕ) * size a) (N : ℕ) (hN : 1 ≤ N) :
    posCount incA size sg N 2 = cyc incA size sg N 2 +
      (1 / 2 : ℚ) * ∑ j ∈ range (N + 1), cyc incA size sg j 1 * cyc incA size sg (N - j) 1 := by
  have h := pos_rec1 (sg := sg) hsize hM N 2
  have hterm : ∀ m ∈ range N, ((m + 1 : ℕ) : ℚ) * ∑ d ∈ range 2,
      cyc incA size sg (m + 1) ((d : ℤ) + 1) * posCount incA size sg (N - 1 - m) ((2 : ℕ) - 1 - (d : ℤ)) =
      ((m + 1 : ℕ) : ℚ) * cyc incA size sg (m + 1) 1 * cyc incA size sg (N - 1 - m) 1 +
        if m = N - 1 then (N : ℚ) * cyc incA size sg N 2 else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    rw [pos_one hsize hM, posCount_zero sg hsize]
    by_cases hmN : m = N - 1
    · rw [if_pos (by omega), if_pos hmN, show m + 1 = N by omega]
      have : (N : ℚ) = m + 1 := by exact_mod_cast (show N = m + 1 by omega)
      push_cast; rw [this]; ring
    · rw [if_neg (by omega), if_neg hmN]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' (range N) (N - 1),
    if_pos (Finset.mem_range.2 (by omega))] at h
  -- symmetrise the pairs of cycles
  set c := fun j => cyc incA size sg j 1
  have hS : ∑ m ∈ range N, ((m + 1 : ℕ) : ℚ) * c (m + 1) * c (N - 1 - m) =
      ∑ j ∈ range (N + 1), (j : ℚ) * c j * c (N - j) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm; rw [show N - 1 - m = N - (m + 1) by omega]
  have hR : ∑ j ∈ range (N + 1), (j : ℚ) * c j * c (N - j) =
      ∑ j ∈ range (N + 1), ((N : ℚ) - j) * c j * c (N - j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show N + 1 - 1 - j = N - j by omega, show N - (N - j) = j by omega, Nat.cast_sub (by omega)]; ring
  have h2 : 2 * ∑ j ∈ range (N + 1), (j : ℚ) * c j * c (N - j) = N * ∑ j ∈ range (N + 1), c j * c (N - j) := by
    rw [two_mul]; nth_rewrite 2 [hR]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hS] at h
  simp only [Nat.cast_ofNat] at h
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  apply mul_left_cancel₀ hN'
  rw [h]
  linear_combination h2 / 2

end Slit236
