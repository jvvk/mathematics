/-
Gasull Problem 21 (random Hurwitz and Schur polynomials): the algebraic core.

Formalised here (Section 2 of the paper "The probability that a Gaussian random polynomial
is Hurwitz or Schur stable"):
* `HStable`, `SStable`: every complex root in the open left half-plane, resp. the open unit disc.
* `norm_eval_neg_le`: for a Hurwitz-stable real polynomial, `‖F(-z)‖ ≤ ‖F(z)‖` when `Re z ≥ 0`
  (root by root, `|z + conj λ|² - |z - λ|² = 4 Re z Re λ`).
* `norm_eval_reflect_le`: for a Schur-stable real polynomial of degree `n`,
  `‖F*(z)‖ ≤ ‖F(z)‖` when `|z| ≥ 1`, with `F* = reflect n F`
  (root by root, `|z - conj a|² - |1 - a z|² = (|z|² - 1)(1 - |a|²)`).
* `hstable_add_comp_neg`, `sstable_add_reflect`: `F + t F(-X)` and `F + t F*` stay stable for `|t| < 1`.
* `hurwitz_step`, `hurwitz_step_inv`, `hurwitz_step_unique`: the one-step bijection
  `(A, t) ↦ (X+1)A + t((X+1)A)(-X)` between stable `A` with `|t| < 1` and stable `B` of positive degree.
* `schur_step`, `schur_step_inv`, `schur_step_unique`: the Szegő-type bijection
  `(P, t) ↦ XP + t (XP)*` for Schur stability.
* `det_one_add_smul_rev`: the Jacobian `det (1 + t R) = (1+t)^⌈m/2⌉ (1-t)^⌊m/2⌋`, `R` the reversal
  matrix, and `coeff_add_reflect_eq_mulVec`, which shows that `1 + t R` is the Schur step on the
  middle coefficients (the other two coordinates are the lead and `t` times it).

Not formalised: the Cayley transport of the Schur Jacobian to the Hurwitz weight
`2^{-n}(1+t)^⌊n/2⌋(1-t)^⌊(n-1)/2⌋` with the normalisation `B(1) = 1`, and everything measure-theoretic
(volumes, the Gaussian integral formula, the rates and monotonicity).

Both bijections are classical (Schur-Cohn and its Cayley image); they are formalised here
because the measure-theoretic results of the paper are built on them.
-/
import Mathlib
import LeanProofs.GasullHurwitz.Adjacent

open Polynomial Complex ComplexConjugate

namespace GasullHurwitz

/-- Hurwitz stability of a real polynomial: every complex root has negative real part.
(The zero polynomial is not stable: `0` would be a root.) -/
def HStable (p : ℝ[X]) : Prop := ∀ z : ℂ, aeval z p = 0 → z.re < 0

/-- Schur stability of a real polynomial: every complex root lies in the open unit disc. -/
def SStable (p : ℝ[X]) : Prop := ∀ z : ℂ, aeval z p = 0 → ‖z‖ < 1

lemma aeval_eq_eval_map (p : ℝ[X]) (z : ℂ) : aeval z p = (p.map (algebraMap ℝ ℂ)).eval z := by
  rw [aeval_def, eval_map]

/-- Root-product formula over `ℂ`. -/
lemma eval_eq_lc_mul_prod (q : ℂ[X]) (z : ℂ) :
    q.eval z = q.leadingCoeff * (q.roots.map fun a => z - a).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits q))
  conv_lhs => rw [← h]
  simp [eval_multiset_prod, Multiset.map_map]

lemma norm_eval_eq (q : ℂ[X]) (z : ℂ) :
    ‖q.eval z‖ = ‖q.leadingCoeff‖ * (q.roots.map fun a => ‖z - a‖).prod := by
  rw [eval_eq_lc_mul_prod, norm_mul, Multiset.norm_prod_map]

lemma aeval_conj (p : ℝ[X]) (z : ℂ) : aeval (conj z) p = conj (aeval z p) := by
  have := aeval_algHom_apply (Complex.conjAe.toAlgHom) z p
  simpa using this

lemma norm_aeval_conj (p : ℝ[X]) (z : ℂ) : ‖aeval (conj z) p‖ = ‖aeval z p‖ := by
  rw [aeval_conj, Complex.norm_conj]

lemma mem_roots_map {p : ℝ[X]} {a : ℂ} (ha : a ∈ (p.map (algebraMap ℝ ℂ)).roots) :
    aeval a p = 0 := by
  rw [aeval_eq_eval_map]
  exact (mem_roots'.mp ha).2

lemma HStable.ne_zero {p : ℝ[X]} (h : HStable p) : p ≠ 0 := by
  rintro rfl
  have := h 0 (by simp)
  simp at this

lemma SStable.ne_zero {p : ℝ[X]} (h : SStable p) : p ≠ 0 := by
  rintro rfl
  have := h 2 (by simp)
  norm_num at this

/-! ### The two root-by-root inequalities -/

lemma normSq_half_plane (z a : ℂ) :
    Complex.normSq (z + conj a) - Complex.normSq (z - a) = 4 * z.re * a.re := by
  simp [Complex.normSq_apply]; ring

lemma norm_add_conj_le {z a : ℂ} (hz : 0 ≤ z.re) (ha : a.re < 0) : ‖z + conj a‖ ≤ ‖z - a‖ := by
  have h := normSq_half_plane z a
  have : Complex.normSq (z + conj a) ≤ Complex.normSq (z - a) := by nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

lemma norm_add_conj_lt {z a : ℂ} (hz : 0 < z.re) (ha : a.re < 0) : ‖z + conj a‖ < ‖z - a‖ := by
  have h := normSq_half_plane z a
  have : Complex.normSq (z + conj a) < Complex.normSq (z - a) := by nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

lemma normSq_disc (z a : ℂ) :
    Complex.normSq (z - conj a) - Complex.normSq (1 - a * z) =
      (Complex.normSq z - 1) * (1 - Complex.normSq a) := by
  simp [Complex.normSq_apply]; ring

lemma norm_one_sub_mul_le {z a : ℂ} (hz : 1 ≤ ‖z‖) (ha : ‖a‖ < 1) :
    ‖1 - a * z‖ ≤ ‖z - conj a‖ := by
  have h := normSq_disc z a
  have hz' : 1 ≤ Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have ha' : Complex.normSq a < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have : Complex.normSq (1 - a * z) ≤ Complex.normSq (z - conj a) := by nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-! ### Reflection inequalities -/

lemma aeval_ofReal (p : ℝ[X]) (y : ℝ) : aeval (y : ℂ) p = ((p.eval y : ℝ) : ℂ) := by
  have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) y p
  simpa using this

lemma norm_conj_neg_sub (z a : ℂ) : ‖conj (-z) - a‖ = ‖z + conj a‖ := by
  rw [← Complex.norm_conj, ← norm_neg]
  congr 1
  simp [map_sub]; ring

/-- For a Hurwitz-stable real polynomial, `‖F(-z)‖ ≤ ‖F(z)‖` on the closed right half-plane. -/
theorem norm_eval_neg_le {F : ℝ[X]} (hF : HStable F) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖aeval (-z) F‖ ≤ ‖aeval z F‖ := by
  rw [← norm_aeval_conj F (-z), aeval_eq_eval_map, aeval_eq_eval_map, norm_eval_eq,
    norm_eval_eq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Multiset.prod_map_le_prod_map₀
  · exact fun _ _ => norm_nonneg _
  · intro a ha
    rw [norm_conj_neg_sub]
    exact norm_add_conj_le hz (hF a (mem_roots_map ha))

/-- Strict version at a real point `x > 0`, for positive degree. -/
theorem abs_eval_neg_lt {F : ℝ[X]} (hF : HStable F) (hdeg : 0 < F.natDegree) {x : ℝ}
    (hx : 0 < x) : |F.eval (-x)| < |F.eval x| := by
  set q := F.map (algebraMap ℝ ℂ) with hq
  have hcast : ∀ y : ℝ, |F.eval y| = ‖q.eval (y : ℂ)‖ := by
    intro y
    rw [hq, ← aeval_eq_eval_map, aeval_ofReal, Complex.norm_real, Real.norm_eq_abs]
  by_cases h0 : F.eval (-x) = 0
  · rw [h0, abs_zero, abs_pos]
    intro h1
    have := hF (x : ℂ) (by rw [aeval_ofReal, h1, Complex.ofReal_zero])
    simp at this; linarith
  rw [hcast, hcast, norm_eval_eq, norm_eval_eq]
  have hroots : q.roots ≠ 0 := by
    intro h
    have hc := splits_iff_card_roots.mp (IsAlgClosed.splits q)
    rw [h, hq, natDegree_map] at hc
    simp at hc; omega
  have hlc : 0 < ‖q.leadingCoeff‖ := by
    rw [norm_pos_iff, leadingCoeff_ne_zero, hq, Polynomial.map_ne_zero_iff
      (algebraMap ℝ ℂ).injective]
    exact hF.ne_zero
  apply mul_lt_mul_of_pos_left _ hlc
  apply Multiset.prod_map_lt_prod_map hroots
  · intro a ha
    rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    apply h0
    have := mem_roots_map ha
    rw [aeval_ofReal] at this
    exact_mod_cast this
  · intro a ha
    have hre : a.re < 0 := hF a (mem_roots_map ha)
    have := norm_add_conj_lt (z := (x : ℂ)) (by simpa using hx) hre
    have e : ((-x : ℝ) : ℂ) = conj (-(x : ℂ)) := by simp
    rw [e, norm_conj_neg_sub]
    exact this

/-- Evaluation of the reversal: `F*(z) = z^N F(1/z)`, as a product over the roots. -/
lemma norm_aeval_reflect (F : ℝ[X]) {z : ℂ} (hz : z ≠ 0) :
    ‖aeval z (reflect F.natDegree F)‖ =
      ‖(F.map (algebraMap ℝ ℂ)).leadingCoeff‖ *
        ((F.map (algebraMap ℝ ℂ)).roots.map fun a => ‖1 - a * z‖).prod := by
  set q := F.map (algebraMap ℝ ℂ) with hq
  have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reflect_mul_pow (algebraMap ℝ ℂ) z⁻¹ F.natDegree F le_rfl
  rw [invOf_eq_inv, inv_inv] at h
  have hcard : Multiset.card q.roots = F.natDegree := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits q), hq, natDegree_map]
  have h2 : aeval z (reflect F.natDegree F) = q.eval z⁻¹ * z ^ F.natDegree := by
    rw [aeval_def, hq, eval_map]
    have hzN : z⁻¹ ^ F.natDegree * z ^ F.natDegree = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
    calc eval₂ (algebraMap ℝ ℂ) z (reflect F.natDegree F)
        = eval₂ (algebraMap ℝ ℂ) z (reflect F.natDegree F) *
            (z⁻¹ ^ F.natDegree * z ^ F.natDegree) := by rw [hzN, mul_one]
      _ = _ := by rw [← mul_assoc, h]
  rw [h2, norm_mul, norm_eval_eq, norm_pow, mul_assoc]
  congr 1
  rw [← hcard, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  rw [← norm_mul]
  congr 1
  field_simp

/-- For a Schur-stable real polynomial of degree `n`, `‖F*(z)‖ ≤ ‖F(z)‖` for `|z| ≥ 1`. -/
theorem norm_eval_reflect_le {F : ℝ[X]} (hF : SStable F) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖aeval z (reflect F.natDegree F)‖ ≤ ‖aeval z F‖ := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  rw [norm_aeval_reflect F hz0, ← norm_aeval_conj F z, aeval_eq_eval_map, norm_eval_eq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Multiset.prod_map_le_prod_map₀
  · exact fun _ _ => norm_nonneg _
  · intro a ha
    have := norm_one_sub_mul_le hz (hF a (mem_roots_map ha))
    calc ‖1 - a * z‖ ≤ ‖z - conj a‖ := this
      _ = ‖conj z - a‖ := by rw [← Complex.norm_conj]; simp

/-! ### Stability is preserved by the one-step maps -/

lemma aeval_add_C_mul_comp (F : ℝ[X]) (t : ℝ) (z : ℂ) :
    aeval z (F + C t * F.comp (-X)) = aeval z F + (t : ℂ) * aeval (-z) F := by
  simp [aeval_comp]

/-- `F + t F(-X)` is Hurwitz stable when `F` is and `|t| < 1`. -/
theorem hstable_add_comp_neg {F : ℝ[X]} (hF : HStable F) {t : ℝ} (ht : |t| < 1) :
    HStable (F + C t * F.comp (-X)) := by
  intro z hz
  by_contra hre
  rw [not_lt] at hre
  rw [aeval_add_C_mul_comp] at hz
  have hz' : aeval z F = -((t : ℂ) * aeval (-z) F) := eq_neg_of_add_eq_zero_left hz
  have hpos : 0 < ‖aeval z F‖ := norm_pos_iff.mpr fun h => by have := hF z h; linarith
  have hle := norm_eval_neg_le hF hre
  have : ‖aeval z F‖ ≤ |t| * ‖aeval z F‖ := by
    calc ‖aeval z F‖ = |t| * ‖aeval (-z) F‖ := by
          rw [hz', norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |t| * ‖aeval z F‖ := by gcongr
  nlinarith

/-- `F + t F*` is Schur stable when `F` is and `|t| < 1` (`F* = reflect (natDegree F) F`). -/
theorem sstable_add_reflect {F : ℝ[X]} (hF : SStable F) {t : ℝ} (ht : |t| < 1) :
    SStable (F + C t * reflect F.natDegree F) := by
  intro z hz
  by_contra hre
  rw [not_lt] at hre
  have hz2 : aeval z F + (t : ℂ) * aeval z (reflect F.natDegree F) = 0 := by
    simpa using hz
  have hz' : aeval z F = -((t : ℂ) * aeval z (reflect F.natDegree F)) :=
    eq_neg_of_add_eq_zero_left hz2
  have hpos : 0 < ‖aeval z F‖ := norm_pos_iff.mpr fun h => by have := hF z h; linarith
  have hle := norm_eval_reflect_le hF hre
  have : ‖aeval z F‖ ≤ |t| * ‖aeval z F‖ := by
    calc ‖aeval z F‖ = |t| * ‖aeval z (reflect F.natDegree F)‖ := by
          rw [hz', norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |t| * ‖aeval z F‖ := by gcongr
  nlinarith

lemma HStable.mul {p q : ℝ[X]} (hp : HStable p) (hq : HStable q) : HStable (p * q) := by
  intro z hz
  rw [map_mul, mul_eq_zero] at hz
  exact hz.elim (hp z) (hq z)

lemma SStable.mul {p q : ℝ[X]} (hp : SStable p) (hq : SStable q) : SStable (p * q) := by
  intro z hz
  rw [map_mul, mul_eq_zero] at hz
  exact hz.elim (hp z) (hq z)

lemma hstable_X_add_one : HStable (X + 1) := by
  intro z hz
  have : z = -1 := by simpa [add_eq_zero_iff_eq_neg] using hz
  simp [this]

lemma sstable_X : SStable X := by
  intro z hz
  have : z = 0 := by simpa using hz
  simp [this]

lemma HStable.C_mul {p : ℝ[X]} (hp : HStable p) {c : ℝ} (hc : c ≠ 0) : HStable (C c * p) := by
  intro z hz
  rw [map_mul, mul_eq_zero, aeval_C] at hz
  exact hz.elim (fun h => absurd h (by simpa using hc)) (hp z)

lemma SStable.C_mul {p : ℝ[X]} (hp : SStable p) {c : ℝ} (hc : c ≠ 0) : SStable (C c * p) := by
  intro z hz
  rw [map_mul, mul_eq_zero, aeval_C] at hz
  exact hz.elim (fun h => absurd h (by simpa using hc)) (hp z)

lemma HStable.of_mul_left {p q : ℝ[X]} (h : HStable (p * q)) : HStable q := by
  intro z hz
  exact h z (by rw [map_mul, hz, mul_zero])

lemma SStable.of_mul_left {p q : ℝ[X]} (h : SStable (p * q)) : SStable q := by
  intro z hz
  exact h z (by rw [map_mul, hz, mul_zero])

/-! ### The Hurwitz step `(A, t) ↦ (X+1)A + t((X+1)A)(-X)` -/

/-- The one-step map of the Hurwitz recursion. -/
noncomputable def hstep (A : ℝ[X]) (t : ℝ) : ℝ[X] :=
  (X + 1) * A + C t * ((X + 1) * A).comp (-X)

lemma comp_neg_X_comp_neg_X (p : ℝ[X]) : (p.comp (-X)).comp (-X) = p := by
  rw [comp_assoc]; simp

lemma natDegree_add_C_mul_comp_neg {F : ℝ[X]} (hF : F ≠ 0) {t : ℝ} (ht : |t| < 1) :
    (F + C t * F.comp (-X)).natDegree = F.natDegree := by
  have hnd : (F.comp (-X)).natDegree = F.natDegree := by
    rw [natDegree_comp]; simp
  have hlc : (F.comp (-X)).leadingCoeff = F.leadingCoeff * (-1) ^ F.natDegree := by
    rw [leadingCoeff_comp (by simp)]; simp
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_add_le_of_degree_le le_rfl
    calc (C t * F.comp (-X)).natDegree ≤ (F.comp (-X)).natDegree := natDegree_C_mul_le _ _
      _ = F.natDegree := hnd
  · rw [coeff_add, coeff_C_mul, ← hnd, coeff_natDegree, hlc, hnd, coeff_natDegree]
    have h1 : 1 + t * (-1) ^ F.natDegree ≠ 0 := by
      rcases neg_one_pow_eq_or ℝ F.natDegree with h | h <;> rw [h] <;>
        · intro h0; rw [abs_lt] at ht; linarith
    have : F.leadingCoeff + t * (F.leadingCoeff * (-1) ^ F.natDegree) =
        F.leadingCoeff * (1 + t * (-1) ^ F.natDegree) := by ring
    rw [this]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hF) h1

/-- Forward direction: `hstep A t` is Hurwitz stable of degree `deg A + 1`. -/
theorem hurwitz_step {A : ℝ[X]} (hA : HStable A) {t : ℝ} (ht : |t| < 1) :
    HStable (hstep A t) ∧ (hstep A t).natDegree = A.natDegree + 1 := by
  have hF : HStable ((X + 1) * A) := hstable_X_add_one.mul hA
  refine ⟨hstable_add_comp_neg hF ht, ?_⟩
  have hX : (X + 1 : ℝ[X]) = X + C 1 := by simp
  rw [hstep, natDegree_add_C_mul_comp_neg hF.ne_zero ht, hX, natDegree_mul (X_add_C_ne_zero 1)
    hA.ne_zero, natDegree_X_add_C, add_comm]

lemma eval_hstep_one (A : ℝ[X]) (t : ℝ) : (hstep A t).eval 1 = 2 * A.eval 1 := by
  simp only [hstep, eval_add, eval_mul, eval_C, eval_comp, eval_neg, eval_X, eval_one]; ring

lemma eval_hstep_neg_one (A : ℝ[X]) (t : ℝ) : (hstep A t).eval (-1) = t * (2 * A.eval 1) := by
  simp only [hstep, eval_add, eval_mul, eval_C, eval_comp, eval_neg, eval_X, eval_one, neg_neg]
  ring

lemma HStable.eval_one_ne_zero {p : ℝ[X]} (hp : HStable p) : p.eval 1 ≠ 0 := by
  intro h
  have := hp 1 (by rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, aeval_ofReal, h]; simp)
  norm_num at this

/-- Inverse direction: every Hurwitz-stable `B` of positive degree is `hstep A t` with
`A` stable and `|t| < 1`; explicitly `t = B(-1)/B(1)`. -/
theorem hurwitz_step_inv {B : ℝ[X]} (hB : HStable B) (hdeg : 0 < B.natDegree) :
    ∃ A t, HStable A ∧ |t| < 1 ∧ hstep A t = B := by
  set t := B.eval (-1) / B.eval 1 with htdef
  have h1 : B.eval 1 ≠ 0 := hB.eval_one_ne_zero
  have ht : |t| < 1 := by
    rw [htdef, abs_div, div_lt_one (abs_pos.mpr h1)]
    exact abs_eval_neg_lt hB hdeg one_pos
  have ht2 : 1 - t ^ 2 ≠ 0 := by
    have : t ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one]; exact ht
    linarith
  set c := 1 / (1 - t ^ 2) with hc
  have hc1 : c * (1 - t ^ 2) = 1 := by rw [hc]; field_simp
  set F := C c * (B + C (-t) * B.comp (-X)) with hF
  have hFs : HStable F :=
    (hstable_add_comp_neg hB (by rwa [abs_neg])).C_mul (by rw [hc]; simpa using ht2)
  have hroot : F.IsRoot (-1) := by
    rw [IsRoot, hF]
    simp only [eval_mul, eval_C, eval_add, eval_comp, eval_neg, eval_X, neg_neg]
    rw [htdef]; field_simp; ring
  set A := F /ₘ (X - C (-1)) with hA
  have hXA : (X + 1) * A = F := by
    have := (mul_divByMonic_eq_iff_isRoot (p := F) (a := -1)).mpr hroot
    rw [← hA] at this
    simpa [sub_eq_add_neg] using this
  refine ⟨A, t, ?_, ht, ?_⟩
  · rw [← hXA] at hFs; exact hFs.of_mul_left
  · rw [hstep, hXA, hF]
    have key : C c * (1 - C t ^ 2) = (1 : ℝ[X]) := by
      rw [← C_pow, ← C_1, ← C_sub, ← C_mul, hc1]
    simp only [C_neg, neg_mul, mul_comp, C_comp, add_comp, neg_comp, comp_neg_X_comp_neg_X]
    linear_combination B * key

/-- Uniqueness: `hstep` is injective on stable `A`. -/
theorem hurwitz_step_unique {A A' : ℝ[X]} (hA : HStable A) {t t' : ℝ}
    (ht : |t| < 1) (h : hstep A t = hstep A' t') : A = A' ∧ t = t' := by
  have e1 := congrArg (eval 1) h
  have e2 := congrArg (eval (-1)) h
  rw [eval_hstep_one, eval_hstep_one] at e1
  rw [eval_hstep_neg_one, eval_hstep_neg_one, ← e1] at e2
  have hA1 : 2 * A.eval 1 ≠ 0 := mul_ne_zero two_ne_zero hA.eval_one_ne_zero
  have htt : t = t' := mul_right_cancel₀ hA1 e2
  subst htt
  refine ⟨?_, rfl⟩
  set D := (X + 1) * A - (X + 1) * A' with hD
  have hD0 : D + C t * D.comp (-X) = 0 := by
    rw [hD, sub_comp]
    have := h
    simp only [hstep] at this
    linear_combination this
  have hD1 : D.comp (-X) + C t * D = 0 := by
    have := congrArg (fun p => p.comp (-X)) hD0
    simpa [add_comp, mul_comp, comp_neg_X_comp_neg_X] using this
  have hD2 : (1 - C t ^ 2) * D = 0 := by linear_combination hD0 - C t * hD1
  have hne : (1 - C t ^ 2 : ℝ[X]) ≠ 0 := by
    rw [← C_pow, ← C_1, ← C_sub, Ne, C_eq_zero, sub_eq_zero]
    intro h1
    have : t ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one]; exact ht
    linarith
  have hD3 : D = 0 := (mul_eq_zero.mp hD2).resolve_left hne
  rw [hD, sub_eq_zero] at hD3
  exact mul_left_cancel₀ (X_add_C_ne_zero 1) hD3

/-! ### The Schur step `(P, t) ↦ XP + t (XP)*` (Szegő recursion) -/

/-- The one-step map of the Schur recursion; `(XP)*` is the reversal in degree `deg P + 1`. -/
noncomputable def sstep (P : ℝ[X]) (t : ℝ) : ℝ[X] :=
  X * P + C t * reflect (P.natDegree + 1) (X * P)

/-- Coefficients of `F + t F*`: on coefficient vectors this is `1 + t R`, `R` the reversal. -/
lemma coeff_add_reflect (F : ℝ[X]) (n : ℕ) (t : ℝ) {i : ℕ} (hi : i ≤ n) :
    (F + C t * reflect n F).coeff i = F.coeff i + t * F.coeff (n - i) := by
  rw [coeff_add, coeff_C_mul, coeff_reflect, revAt_le hi]

lemma natDegree_add_reflect_le (F : ℝ[X]) (t : ℝ) :
    (F + C t * reflect F.natDegree F).natDegree ≤ F.natDegree := by
  apply natDegree_add_le_of_degree_le le_rfl
  calc (C t * reflect F.natDegree F).natDegree ≤ (reflect F.natDegree F).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ max F.natDegree F.natDegree := natDegree_reflect_le
    _ = F.natDegree := max_self _

/-- Forward direction: `sstep P t` is Schur stable of degree `deg P + 1`. -/
theorem schur_step {P : ℝ[X]} (hP : SStable P) {t : ℝ} (ht : |t| < 1) :
    SStable (sstep P t) ∧ (sstep P t).natDegree = P.natDegree + 1 := by
  have hF : SStable (X * P) := sstable_X.mul hP
  have hd : (X * P).natDegree = P.natDegree + 1 := natDegree_X_mul hP.ne_zero
  have hs := sstable_add_reflect hF ht
  rw [hd] at hs
  refine ⟨hs, ?_⟩
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have := natDegree_add_reflect_le (X * P) t
    rw [hd] at this; exact this
  · rw [sstep, coeff_add_reflect _ _ _ le_rfl, Nat.sub_self, coeff_X_mul_zero, mul_zero,
      add_zero, ← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hF.ne_zero

/-- `|B(0)| < |lead B|` for a Schur-stable `B` of positive degree. -/
lemma abs_coeff_zero_lt {B : ℝ[X]} (hB : SStable B) (hdeg : 0 < B.natDegree) :
    |B.coeff 0| < |B.leadingCoeff| := by
  have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB.ne_zero
  by_cases h0 : B.coeff 0 = 0
  · rw [h0, abs_zero]; exact abs_pos.mpr hlc
  set q := B.map (algebraMap ℝ ℂ) with hq
  have hq0 : ‖q.eval 0‖ = |B.coeff 0| := by
    rw [← coeff_zero_eq_eval_zero, hq, coeff_map]; simp
  have hqlc : ‖q.leadingCoeff‖ = |B.leadingCoeff| := by
    rw [hq, leadingCoeff_map]; simp
  have hroots : q.roots ≠ 0 := by
    intro h
    have hc := splits_iff_card_roots.mp (IsAlgClosed.splits q)
    rw [h, hq, natDegree_map] at hc
    simp at hc; omega
  have hprod : (q.roots.map fun a => ‖(0 : ℂ) - a‖).prod < (q.roots.map fun _ => (1 : ℝ)).prod := by
    apply Multiset.prod_map_lt_prod_map hroots
    · intro a ha
      rw [zero_sub, norm_neg, norm_pos_iff]
      rintro rfl
      apply h0
      have := mem_roots_map ha
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, aeval_ofReal, ← coeff_zero_eq_eval_zero] at this
      exact_mod_cast this
    · intro a ha
      rw [zero_sub, norm_neg]
      exact hB a (mem_roots_map ha)
  rw [Multiset.map_const', Multiset.prod_replicate, one_pow] at hprod
  rw [← hq0, ← hqlc, norm_eval_eq]
  have : 0 < ‖q.leadingCoeff‖ := by rw [hqlc]; exact abs_pos.mpr hlc
  calc ‖q.leadingCoeff‖ * (q.roots.map fun a => ‖(0 : ℂ) - a‖).prod
      < ‖q.leadingCoeff‖ * 1 := mul_lt_mul_of_pos_left hprod this
    _ = ‖q.leadingCoeff‖ := mul_one _

/-- Inverse direction: every Schur-stable `B` of positive degree is `sstep P t` with `P` stable,
`|t| < 1` and `deg P + 1 = deg B`; explicitly `t = B(0)/lead B`. -/
theorem schur_step_inv {B : ℝ[X]} (hB : SStable B) (hdeg : 0 < B.natDegree) :
    ∃ P t, SStable P ∧ |t| < 1 ∧ P.natDegree + 1 = B.natDegree ∧ sstep P t = B := by
  have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB.ne_zero
  set n := B.natDegree with hn
  set t := B.coeff 0 / B.leadingCoeff with htdef
  have ht : |t| < 1 := by
    rw [htdef, abs_div, div_lt_one (abs_pos.mpr hlc)]
    exact abs_coeff_zero_lt hB hdeg
  have ht2 : 1 - t ^ 2 ≠ 0 := by
    have : t ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one]; exact ht
    linarith
  set c := 1 / (1 - t ^ 2) with hc
  have hc1 : c * (1 - t ^ 2) = 1 := by rw [hc]; field_simp
  have hc0 : c ≠ 0 := by rw [hc]; simpa using ht2
  set F := C c * (B + C (-t) * reflect n B) with hF
  have hFs : SStable F := (sstable_add_reflect hB (by rwa [abs_neg])).C_mul hc0
  have hcoeffn : B.coeff n = B.leadingCoeff := rfl
  have hF0 : F.coeff 0 = 0 := by
    rw [hF, coeff_C_mul, coeff_add_reflect _ _ _ (Nat.zero_le _), Nat.sub_zero, hcoeffn, htdef]
    field_simp; ring
  have hFn : F.coeff n = B.leadingCoeff := by
    rw [hF, coeff_C_mul, coeff_add_reflect _ _ _ le_rfl, Nat.sub_self, hcoeffn]
    have : B.coeff 0 = t * B.leadingCoeff := by rw [htdef]; field_simp
    rw [this]
    linear_combination B.leadingCoeff * hc1
  have hFdeg : F.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [hF]
      calc (C c * (B + C (-t) * reflect n B)).natDegree
          ≤ (B + C (-t) * reflect n B).natDegree := natDegree_C_mul_le _ _
        _ ≤ n := natDegree_add_reflect_le B (-t)
    · rw [hFn]; exact hlc
  obtain ⟨P, hXP⟩ := X_dvd_iff.mpr hF0
  have hP0 : P ≠ 0 := by rintro rfl; rw [mul_zero] at hXP; exact hFs.ne_zero hXP
  have hPdeg : P.natDegree + 1 = n := by rw [← natDegree_X_mul hP0, ← hXP, hFdeg]
  refine ⟨P, t, ?_, ht, hPdeg, ?_⟩
  · rw [hXP] at hFs; exact hFs.of_mul_left
  · rw [sstep, hPdeg, ← hXP, hF, reflect_C_mul, reflect_add, reflect_C_mul, reflect_reflect]
    have key : C c * (1 - C t ^ 2) = (1 : ℝ[X]) := by
      rw [← C_pow, ← C_1, ← C_sub, ← C_mul, hc1]
    simp only [C_neg]
    linear_combination B * key

/-- Uniqueness: `sstep` is injective on stable `P`. -/
theorem schur_step_unique {P P' : ℝ[X]} (hP : SStable P) (hP' : SStable P') {t t' : ℝ}
    (ht : |t| < 1) (ht' : |t'| < 1) (h : sstep P t = sstep P' t') : P = P' ∧ t = t' := by
  have hd := (schur_step hP ht).2
  have hd' := (schur_step hP' ht').2
  have hm : P'.natDegree = P.natDegree := by rw [h] at hd; omega
  set m := P.natDegree + 1 with hmdef
  have c0 : ∀ (Q : ℝ[X]) (s : ℝ), (sstep Q s).coeff 0 = s * Q.leadingCoeff := by
    intro Q s
    rw [sstep, coeff_add_reflect _ _ _ (Nat.zero_le _), coeff_X_mul_zero, Nat.sub_zero,
      coeff_X_mul, zero_add, coeff_natDegree]
  have cm : ∀ (Q : ℝ[X]) (s : ℝ), (sstep Q s).coeff (Q.natDegree + 1) = Q.leadingCoeff := by
    intro Q s
    rw [sstep, coeff_add_reflect _ _ _ le_rfl, Nat.sub_self, coeff_X_mul_zero, mul_zero,
      add_zero, coeff_X_mul, coeff_natDegree]
  have e0 := congrArg (fun p => p.coeff 0) h
  have em := congrArg (fun p => p.coeff m) h
  rw [c0, c0] at e0
  rw [hmdef, cm] at em
  rw [← hm, cm] at em
  rw [← em] at e0
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP.ne_zero
  have htt : t = t' := mul_right_cancel₀ hlc e0
  subst htt
  refine ⟨?_, rfl⟩
  set D := X * P - X * P' with hD
  have hD0 : D + C t * reflect m D = 0 := by
    rw [hD, reflect_sub, hmdef]
    have := h
    simp only [sstep, hm] at this
    linear_combination this
  have hD1 : reflect m D + C t * D = 0 := by
    have := congrArg (reflect m) hD0
    rwa [reflect_add, reflect_C_mul, reflect_reflect, reflect_zero] at this
  have hD2 : (1 - C t ^ 2) * D = 0 := by linear_combination hD0 - C t * hD1
  have hne : (1 - C t ^ 2 : ℝ[X]) ≠ 0 := by
    rw [← C_pow, ← C_1, ← C_sub, Ne, C_eq_zero, sub_eq_zero]
    intro h1
    have : t ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one]; exact ht
    linarith
  have hD3 : D = 0 := (mul_eq_zero.mp hD2).resolve_left hne
  rw [hD, sub_eq_zero] at hD3
  exact mul_left_cancel₀ X_ne_zero hD3

/-! ### The Jacobian `det (1 + t R)` -/

/-- The reversal matrix on `Fin m`. -/
def revMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j => if j = Fin.rev i then 1 else 0

/-- On the middle coefficients `1, …, n-1` of `F = XP`, the map `F ↦ F + t F*` is `1 + t R`. -/
lemma coeff_add_reflect_eq_mulVec (F : ℝ[X]) (n : ℕ) (t : ℝ) (i : Fin (n - 1)) :
    (F + C t * reflect n F).coeff (i + 1) =
      ((1 + t • revMat (n - 1)).mulVec fun j => F.coeff (j + 1)) i := by
  have hi : (i : ℕ) + 1 ≤ n := by omega
  rw [coeff_add_reflect F n t hi, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  simp only [Matrix.mulVec, dotProduct, revMat, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_rev]
  congr 1
  omega

/-- The block embedding `Fin m ⊕ Fin 2 → Fin (m + 2)`: inner indices, then the two ends. -/
def blockFun (m : ℕ) : Fin m ⊕ Fin 2 → Fin (m + 2)
  | Sum.inl k => ⟨k + 1, by omega⟩
  | Sum.inr a => ⟨a * (m + 1), by have := a.2; interval_cases (a : ℕ) <;> omega⟩

lemma blockFun_bijective (m : ℕ) : Function.Bijective (blockFun m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro (k | a) (l | b) h <;> simp only [blockFun, Fin.mk.injEq] at h
  · congr 1; exact Fin.ext (by omega)
  · have := b.2; interval_cases hb : (b : ℕ) <;> omega
  · have := a.2; interval_cases ha : (a : ℕ) <;> omega
  · congr 1
    have := a.2; have := b.2
    apply Fin.ext
    interval_cases ha : (a : ℕ) <;> interval_cases hb : (b : ℕ) <;> omega

/-- The block equivalence `Fin m ⊕ Fin 2 ≃ Fin (m + 2)`. -/
noncomputable def blockEquiv (m : ℕ) : Fin m ⊕ Fin 2 ≃ Fin (m + 2) :=
  Equiv.ofBijective _ (blockFun_bijective m)

lemma submatrix_blockEquiv (m : ℕ) (t : ℝ) :
    (1 + t • revMat (m + 2)).submatrix (blockEquiv m) (blockEquiv m) =
      Matrix.fromBlocks (1 + t • revMat m) 0 0 !![1, t; t, 1] := by
  ext (k | a) (l | b)
  · have := k.2; have := l.2
    simp only [Matrix.submatrix_apply, blockEquiv, Equiv.ofBijective_apply, blockFun,
      Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      revMat, smul_eq_mul, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl | (exfalso; omega)
  · have := b.2; have := k.2
    simp only [Matrix.submatrix_apply, blockEquiv, Equiv.ofBijective_apply, blockFun,
      Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      revMat, smul_eq_mul, Fin.ext_iff, Fin.val_rev, Matrix.zero_apply]
    interval_cases hb : (b : ℕ) <;> simp
    · intro h; exfalso; omega
    · split_ifs <;> first | (exfalso; omega) | simp
  · have := a.2; have := l.2
    simp only [Matrix.submatrix_apply, blockEquiv, Equiv.ofBijective_apply, blockFun,
      Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      revMat, smul_eq_mul, Fin.ext_iff, Fin.val_rev, Matrix.zero_apply]
    interval_cases ha : (a : ℕ) <;> simp
    · intro h; exfalso; omega
    · omega
  · fin_cases a <;> fin_cases b <;>
      simp [Matrix.submatrix_apply, blockEquiv, blockFun, revMat, Fin.ext_iff, Fin.val_rev]

/-- The Jacobian of the Schur step on the middle coefficients:
`det (1 + t R_m) = (1 + t)^⌈m/2⌉ (1 - t)^⌊m/2⌋`. With `m = j - 1` this is
`(1 + t)^⌊j/2⌋ (1 - t)^⌊(j-1)/2⌋`, the weight `J_j(t)` of the paper. -/
theorem det_one_add_smul_rev (t : ℝ) :
    ∀ m : ℕ, (1 + t • revMat m).det = (1 + t) ^ ((m + 1) / 2) * (1 - t) ^ (m / 2)
  | 0 => by simp [Matrix.det_isEmpty]
  | 1 => by
      rw [Matrix.det_unique]
      simp [revMat]
  | m + 2 => by
      rw [← Matrix.det_submatrix_equiv_self (blockEquiv m), submatrix_blockEquiv,
        Matrix.det_fromBlocks_zero₂₁, det_one_add_smul_rev t m, Matrix.det_fin_two_of]
      have h1 : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      have h2 : (m + 2) / 2 = m / 2 + 1 := by omega
      rw [h1, h2, pow_succ, pow_succ]
      ring

end GasullHurwitz
