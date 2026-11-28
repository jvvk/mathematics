import LeanProofs.Slit236.Lemma4ii
import LeanProofs.Slit236.CoeffGen
import LeanProofs.Slit236.Lemma4Coeff

/-!
# Stanley's Problems 236–237: Lemma 4(ii), coefficientwise

Atoms have a size `≥ 1`, an increment and a sign. The weight of an atom is `sgn · Y^(inc + M·size) · X^size` in
`ℚ[Y][X]`, where the shift `M` makes every exponent of `Y` nonnegative (`inc a + M · size a ≥ 0`); a word of size `N`
and increment `D` then has weight `sgn · Y^(D + M N) X^N`, so the pair of exponents records `(N, D)`.

`posCount N D` is the signed number of words of size `N` and increment `D` with positive partial increments, and
`cyc m d` is the cyclic weight `c(m, d) = ∑ sgn(w)/k(w)` over words of size `m` and increment `d` (words of size `m`
have at most `m` atoms). `lemma4ii`: **two classes of atoms with equal cyclic weights `c(m, d)` for `d ≥ 1` have equal
`posCount`**, the consequence of Lemma 4(ii) used in the note.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset Polynomial

variable {A : Type*} [Fintype A] [DecidableEq A] (incA : A → ℤ) (size : A → ℕ) (sg : A → ℚ) (M : ℕ)

/-- The size- and increment-graded weight of an atom. -/
noncomputable def w2 (a : A) : ℚ[X][X] := C (C (sg a) * (X : ℚ[X]) ^ (incA a + M * size a).toNat) * X ^ size a

/-- The exponent of `Y`. -/
def ex (u : List A) : ℕ := (u.map fun a => (incA a + M * size a).toNat).sum

/-- The size of a word. -/
def sz (u : List A) : ℕ := (u.map size).sum

/-- The sign of a word. -/
def sgw (u : List A) : ℚ := (u.map sg).prod

lemma wW_w2 (u : List A) :
    wW (w2 incA size sg M) u = C (C (sgw sg u) * (X : ℚ[X]) ^ ex incA size M u) * X ^ sz size u := by
  induction u with
  | nil => simp [wW, sgw, ex, sz]
  | cons a u ih =>
    simp only [wW, List.map_cons, List.prod_cons, sgw, ex, sz, List.sum_cons] at ih ⊢
    rw [ih, w2]; simp only [map_mul, map_pow, pow_add]; ring

lemma coeff_coeff_wW (u : List A) (n e : ℕ) :
    ((wW (w2 incA size sg M) u).coeff n).coeff e =
      if sz size u = n ∧ ex incA size M u = e then sgw sg u else 0 := by
  rw [wW_w2, coeff_C_mul_X_pow]
  by_cases h1 : n = sz size u
  · rw [if_pos h1, coeff_C_mul_X_pow]
    by_cases h2 : e = ex incA size M u
    · rw [if_pos h2, if_pos ⟨h1.symm, h2.symm⟩]
    · rw [if_neg h2, if_neg (fun h => h2 h.2.symm)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1.symm), coeff_zero]

variable {incA size M} (hM : ∀ a, 0 ≤ incA a + M * size a)

include hM in
lemma ex_cast (u : List A) : (ex incA size M u : ℤ) = inc incA u + M * sz size u := by
  induction u with
  | nil => simp [ex, inc, sz]
  | cons a u ih =>
    simp only [ex, inc, sz, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.cast_add, ih, Int.toNat_of_nonneg (hM a)]
    push_cast; ring

include hM in
lemma cond_iff (u : List A) (m e : ℕ) :
    (sz size u = m ∧ ex incA size M u = e) ↔ (sz size u = m ∧ inc incA u = (e : ℤ) - M * m) := by
  have hx := ex_cast hM u
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1, h2] at hx; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1, h2] at hx
    exact_mod_cast (by linarith : (ex incA size M u : ℤ) = e)

variable (hsize : ∀ a, 1 ≤ size a)

include hsize in
lemma coeff_wW2_eq_zero {u : List A} {n : ℕ} (h : n < u.length) : (wW (w2 incA size sg M) u).coeff n = 0 := by
  rw [wW_w2, coeff_C_mul_X_pow, if_neg]
  have := length_le_size hsize u
  simp only [sz]; omega

/-! ### The hypotheses of the size recursion -/

variable (incA size M)

open Classical in
lemma WK2_zero : WK2 incA (w2 incA size sg M) 0 = 1 := by
  have : (AW A 0).filter (PosA incA) = {[]} := by
    ext u; simp only [Finset.mem_filter, mem_AW, List.length_eq_zero_iff, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, fun i hi hl => by simp at hl; omega⟩
  rw [WK2]; convert Finset.sum_singleton (fun u => wW (w2 incA size sg M) u) ([] : List A) using 2
  · simp [wW]

lemma WK2_rec_smul (K : ℕ) : ((K + 1 : ℕ) : ℚ) • WK2 incA (w2 incA size sg M) (K + 1) =
    ∑ j ∈ range (K + 1), E2 incA (w2 incA size sg M) (j + 1) * WK2 incA (w2 incA size sg M) (K - j) := by
  rw [Algebra.smul_def, map_natCast]; exact WK2_rec K

variable {incA size M}

include hsize in
lemma vE2 (k a : ℕ) (h : a < k) : (E2 incA (w2 incA size sg M) k).coeff a = 0 := by
  classical
  rw [E2, Ek, finsetSum_coeff]
  exact Finset.sum_eq_zero fun u hu => coeff_wW2_eq_zero sg hsize (by
    rw [(mem_AW.1 (Finset.mem_filter.1 hu).1)]; exact h)

include hsize in
lemma vW2 (K b : ℕ) (h : b < K) : (WK2 incA (w2 incA size sg M) K).coeff b = 0 := by
  classical
  rw [WK2, finsetSum_coeff]
  exact Finset.sum_eq_zero fun u hu => coeff_wW2_eq_zero sg hsize (by
    rw [(mem_AW.1 (Finset.mem_filter.1 hu).1)]; exact h)

/-! ### The counts -/

variable (incA size)

open Classical in
/-- The signed number of words of size `N` and increment `D` with positive partial increments. -/
noncomputable def posCount (N : ℕ) (D : ℤ) : ℚ :=
  ∑ K ∈ range (N + 1), ∑ u ∈ (AW A K).filter (PosA incA), if sz size u = N ∧ inc incA u = D then sgw sg u else 0

open Classical in
/-- The cyclic weight `c(m, d)`. -/
noncomputable def cyc (m : ℕ) (d : ℤ) : ℚ :=
  ∑ k ∈ range (m + 1), (k : ℚ)⁻¹ * ∑ u ∈ AW A k, if sz size u = m ∧ inc incA u = d then sgw sg u else 0

variable {incA size}

include hM in
lemma posCount_eq (N : ℕ) (D : ℤ) : posCount incA size sg N D =
    if 0 ≤ D + M * N then (Wg (WK2 incA (w2 incA size sg M)) N).coeff (D + M * N).toNat else 0 := by
  classical
  split_ifs with hD
  · rw [Wg, finsetSum_coeff, posCount]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [WK2, finsetSum_coeff, finsetSum_coeff]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [coeff_coeff_wW]
    congr 1
    rw [cond_iff hM, Int.toNat_of_nonneg hD, add_sub_cancel_right]
  · rw [posCount]
    refine Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have hx := ex_cast hM u
    rw [h1, h2] at hx
    have : (0 : ℤ) ≤ ex incA size M u := by positivity
    exact hD (by linarith)

include hM in
lemma cg_coeff (m e : ℕ) : (cg (E2 incA (w2 incA size sg M)) m).coeff e =
    if 0 < (e : ℤ) - M * m then cyc incA size sg m ((e : ℤ) - M * m) else 0 := by
  classical
  set d : ℤ := (e : ℤ) - M * m
  rw [cg, finsetSum_coeff]
  have hk : ∀ k, ((E2 incA (w2 incA size sg M) k).coeff m).coeff e =
      if 0 < d then ∑ u ∈ AW A k, (if sz size u = m ∧ inc incA u = d then sgw sg u else 0) else 0 := by
    intro k
    rw [E2, Ek, finsetSum_coeff, finsetSum_coeff, Finset.sum_filter]
    simp only [coeff_coeff_wW, cond_iff hM]
    split_ifs with hd
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : sz size u = m ∧ inc incA u = d
      · rw [if_pos h, if_pos (by rw [h.2]; exact hd)]
      · rw [if_neg h]; split_ifs <;> rfl
    · refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with h1 h2
      · exact absurd (by rw [h2.2] at h1; exact h1) hd
      · rfl
      · rfl
  simp only [algebraMap_eq, coeff_C_mul, hk]
  split_ifs with hd
  · rfl
  · simp

include hM hsize in
/-- **Lemma 4(ii)**: two classes of atoms with equal cyclic weights `c(m, d)`, `d ≥ 1`, have equally many words of
each size and increment with positive partial increments (signed). -/
theorem lemma4ii {B : Type*} [Fintype B] [DecidableEq B] {incB : B → ℤ} {sizeB : B → ℕ} (sgB : B → ℚ)
    (hMB : ∀ b, 0 ≤ incB b + M * sizeB b) (hsizeB : ∀ b, 1 ≤ sizeB b) (N : ℕ)
    (hc : ∀ m ≤ N, ∀ d : ℤ, 0 < d → cyc incA size sg m d = cyc incB sizeB sgB m d) (D : ℤ) :
    posCount incA size sg N D = posCount incB sizeB sgB N D := by
  have key := Wg_eq_of_cg_eq (WK2_zero incA size sg M) (WK2_rec_smul incA size sg M) (vE2 sg hsize)
    (vW2 sg hsize) _ _ (WK2_zero incB sizeB sgB M) (WK2_rec_smul incB sizeB sgB M) (vE2 sgB hsizeB)
    (vW2 sgB hsizeB) N (fun m hm => by
      ext e
      rw [cg_coeff sg hM, cg_coeff sgB hMB]
      split_ifs with hd
      · exact hc m hm _ hd
      · rfl)
  rw [posCount_eq sg hM, posCount_eq sgB hMB, key]

end Slit236
