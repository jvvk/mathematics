import LeanProofs.Saari.CrossingRel

/-!
# Consequences of the crossing relation

The spin of the line is nonzero at a crossing, and the velocities are perpendicular to the line
except possibly in a five-body situation described by explicit real data.
-/

open Finset Complex Filter Topology
open scoped ComplexConjugate

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ}

lemma lineForce_split (o : B) (X : B → ℝ) (i : B) : lineForce m X i
    = (∑ j ∈ univ.erase o, m j * ((X j - X i) * ker (X j - X i)))
      - m o * ((X i - X o) * ker (X i - X o)) := by
  rw [lineForce, ← add_sum_erase univ _ (mem_univ o), ← neg_sub (X i) (X o), ker_neg]; ring

lemma jerkRe_split {o : B} {X α : B → ℝ} {c b : ℝ} (h : ∀ i, i ≠ o → α i - α o = c * (X i - X o) + b)
    {i : B} (hi : i ≠ o) : jerkRe m X α i
    = -2 * c * (∑ j ∈ univ.erase o, m j * ((X j - X i) * ker (X j - X i)))
      + 2 * m o * ((c * (X i - X o) + b) * ker (X i - X o)) := by
  rw [jerkRe, ← add_sum_erase univ _ (mem_univ o), ← neg_sub (X i) (X o), ker_neg,
    ← neg_sub (α i) (α o), h i hi, mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    have : α j - α i = c * (X j - X i) := by linarith [h i hi, h j (mem_erase.1 hj).1]
    rw [this]; ring
  · ring

lemma jerkIm_split {o : B} {X β : B → ℝ} {w d : ℝ} (h : ∀ i, i ≠ o → β i - β o = w * (X i - X o) + d)
    {i : B} (hi : i ≠ o) : jerkIm m X β i
    = w * (∑ j ∈ univ.erase o, m j * ((X j - X i) * ker (X j - X i)))
      - m o * ((w * (X i - X o) + d) * ker (X i - X o)) := by
  rw [jerkIm, ← add_sum_erase univ _ (mem_univ o), ← neg_sub (X i) (X o), ker_neg,
    ← neg_sub (β i) (β o), h i hi, mul_sum, add_comm, sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    have : β j - β i = w * (X j - X i) := by linarith [h i hi, h j (mem_erase.1 hj).1]
    rw [this]; ring
  · ring

lemma snapIm_split {o : B} {X α β : B → ℝ} {c b w d : ℝ} (hX : Function.Injective X)
    (h1 : ∀ i, i ≠ o → α i - α o = c * (X i - X o) + b)
    (h2 : ∀ i, i ≠ o → β i - β o = w * (X i - X o) + d)
    {i : B} (hi : i ≠ o) : snapIm m X α β i
    = -6 * c * w * (∑ j ∈ univ.erase o, m j * ((X j - X i) * ker (X j - X i)))
      + 6 * m o * ((c * (X i - X o) + b) * (w * (X i - X o) + d) / (X i - X o) * ker (X i - X o)) := by
  rw [snapIm, ← add_sum_erase univ _ (mem_univ o), ← neg_sub (X i) (X o), ker_neg,
    ← neg_sub (β i) (β o), ← neg_sub (α i) (α o), h1 i hi, h2 i hi, mul_sum, add_comm]
  have hx : X i - X o ≠ 0 := sub_ne_zero.2 fun e ↦ hi (hX e)
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    have e1 : α j - α i = c * (X j - X i) := by linarith [h1 i hi, h1 j (mem_erase.1 hj).1]
    have e2 : β j - β i = w * (X j - X i) := by linarith [h2 i hi, h2 j (mem_erase.1 hj).1]
    rcases eq_or_ne j i with rfl | hij
    · simp
    have : X j - X i ≠ 0 := sub_ne_zero.2 fun e ↦ hij (hX e)
    rw [e1, e2]; field_simp
  · field_simp

omit [Fintype B] [DecidableEq B] in
lemma Aff.lin {o : B} {X f g : B → ℝ} (hf : Aff o X f) (hg : Aff o X g) (c d : ℝ) :
    Aff o X fun i ↦ c * f i + d * g i := by
  obtain ⟨A, C, h1⟩ := hf
  obtain ⟨A', C', h2⟩ := hg
  exact ⟨c * A + d * A', c * C + d * C', fun i hi ↦ by simp only [h1 i hi, h2 i hi]; ring⟩

omit [Fintype B] [DecidableEq B] in
lemma Aff.congr {o : B} {X f g : B → ℝ} (hf : Aff o X f) (h : ∀ i, i ≠ o → f i = g i) :
    Aff o X g := by
  obtain ⟨A, C, h1⟩ := hf
  exact ⟨A, C, fun i hi ↦ by rw [← h i hi, h1 i hi]⟩

omit [Fintype B] [DecidableEq B] in
/-- Affine form relative to the exceptional label. -/
lemma Aff.relative {o : B} {X g : B → ℝ} (h : Aff o X g) :
    ∃ c b, ∀ i, i ≠ o → g i - g o = c * (X i - X o) + b := by
  obtain ⟨A, C, h1⟩ := h
  exact ⟨C, A + C * X o - g o, fun i hi ↦ by rw [h1 i hi]; ring⟩

namespace RealCrossing

variable {o k l : B} {t : ℝ} {X : B → ℝ} (h : RealCrossing m s q v a o t X)
  (hk : k ≠ o) (hl : l ≠ o) (hkl : k ≠ l)
include h hk hl hkl

/-- The spin `w` of the line, and relation (2). -/
theorem relation : ∃ w d, (∀ i, i ≠ o → (v t i).im - (v t o).im = w * (X i - X o) + d) ∧
    (w = 0 → Aff o X fun i ↦ d * ker (X i - X o)) ∧
    (w ≠ 0 → ∃ c b, (∀ i, i ≠ o → (v t i).re - (v t o).re = c * (X i - X o) + b) ∧
      Aff o X fun i ↦ (6 * b * d / (X i - X o) - (c * d + 2 * w * b)) * ker (X i - X o)) := by
  have hX := h.injective
  have hXkl : X k ≠ X l := fun e ↦ hkl (hX e)
  have hmo := h.solution.positive o
  have aβ : Aff o X fun i ↦ (v t i).im := aff_of_triple hk hl hXkl fun i j n hi hj hn ↦ by
    linarith [(h.triples hi hj hn).1]
  obtain ⟨w, d, hβ⟩ := aβ.relative
  have hβ' : ∀ i j, i ≠ o → j ≠ o → (v t j).im - (v t i).im = w * (X j - X i) := fun i j hi hj ↦ by
    linarith [hβ i hi, hβ j hj]
  refine ⟨w, d, hβ, fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have a1 : Aff o X (jerkIm m X fun i ↦ (v t i).im) :=
      aff_of_triple hk hl hXkl fun i j n hi hj hn ↦ by
        have := (h.triples hi hj hn).2.2.1
        simp only [hβ' i n hi hn, hβ' i j hi hj, hw] at this
        linarith
    refine (a1.lin a1 (-1 / m o) 0).congr fun i hi ↦ ?_
    simp only [jerkIm_split hβ hi, hw]
    field_simp; ring
  · have aα : Aff o X fun i ↦ (v t i).re := aff_of_triple hk hl hXkl fun i j n hi hj hn ↦ by
      have := (h.triples hi hj hn).2.1
      simp only [hβ' i n hi hn, hβ' i j hi hj] at this
      refine mul_left_cancel₀ hw ?_
      linarith
    obtain ⟨c, b, hα⟩ := aα.relative
    have hα' : ∀ i j, i ≠ o → j ≠ o → (v t j).re - (v t i).re = c * (X j - X i) :=
      fun i j hi hj ↦ by linarith [hα i hi, hα j hj]
    refine ⟨c, b, hα, ?_⟩
    set τ := jerkIm m X fun i ↦ (v t i).im with hτ
    set κ := jerkRe m X fun i ↦ (v t i).re with hκ
    set σ := snapIm m X (fun i ↦ (v t i).re) (fun i ↦ (v t i).im) with hσ
    have a1 : Aff o X fun i ↦ τ i - 3 * w * lineForce m X i :=
      aff_of_triple hk hl hXkl fun i j n hi hj hn ↦ by
        have := (h.triples hi hj hn).2.2.1
        simp only [hβ' i n hi hn, hβ' i j hi hj] at this
        linarith
    have a2 : Aff o X fun i ↦ σ i + 4 * c * τ i - 4 * w * κ i :=
      aff_of_triple hk hl hXkl fun i j n hi hj hn ↦ by
        have := (h.triples hi hj hn).2.2.2
        simp only [hβ' i n hi hn, hβ' i j hi hj, hα' i n hi hn, hα' i j hi hj] at this
        linarith
    refine (a1.lin a2 (3 * c / m o) (1 / m o)).congr fun i hi ↦ ?_
    have hx : X i - X o ≠ 0 := sub_ne_zero.2 fun e ↦ hi (hX e)
    simp only [hτ, hκ, hσ, jerkIm_split hβ hi, jerkRe_split hα hi, snapIm_split hX hα hβ hi,
      lineForce_split o X i]
    field_simp; ring

end RealCrossing

/-! ### Identities from the constant potential -/

section Potential

variable (h : Solution m s q v a) (hI : ∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r))
include h hI

lemma power_zero {t : ℝ} (ht : t ∈ s) : pairing m (v t) (a t) = 0 := by
  refine (hasDerivAt_potential (h.position t ht) (h.regular t ht) (h.equation t ht)).unique
    ((hasDerivAt_const t (potential m (q t))).congr_of_eventuallyEq ?_)
  filter_upwards [h.domain.mem_nhds ht] with r hr using potential_const h hI hr ht

lemma power_one {t : ℝ} (ht : t ∈ s) :
    pairing m (v t) (jerk m (q t) (v t)) + pairing m (a t) (a t) = 0 := by
  refine (hasDerivAt_pairing (m := m) (h.velocity t ht) (h.hasDerivAt_force ht)).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [h.domain.mem_nhds ht] with r hr using power_zero h hI hr

lemma power_two {t : ℝ} (ht : t ∈ s) :
    pairing m (v t) (snap m (q t) (v t) (a t)) + 3 * pairing m (a t) (jerk m (q t) (v t)) = 0 := by
  have h1 := (hasDerivAt_pairing (m := m) (h.velocity t ht) (h.hasDerivAt_jerk ht)).add
    (hasDerivAt_pairing (m := m) (h.hasDerivAt_force ht) (h.hasDerivAt_force ht))
  have h2 := h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
    filter_upwards [h.domain.mem_nhds ht] with r hr using power_one h hI hr))
  rw [pairing_comm (jerk m (q t) (v t))] at h2; linarith

end Potential

omit [DecidableEq B] in
lemma pairing_re_im (p u : B → ℂ) :
    pairing m p u = ∑ i, m i * ((p i).re * (u i).re + (p i).im * (u i).im) := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma ker_pos {x : ℝ} (hx : x ≠ 0) : 0 < ker x := by
  have := abs_pos.2 hx; unfold ker; positivity

lemma ker_nonneg (x : ℝ) : 0 ≤ ker x := by unfold ker; positivity

omit [DecidableEq B] in
/-- Pair form of a sum of one-sided terms. -/
lemma pair_sum_skew (g : B → B → ℝ) (hg : ∀ i j, g i j = -g j i) (x : B → ℝ) :
    ∑ i, m i * (x i * ∑ j, m j * g i j) = -(∑ i, ∑ j, m i * m j * ((x j - x i) * g i j)) / 2 := by
  have e1 : ∑ i, m i * (x i * ∑ j, m j * g i j) = ∑ i, ∑ j, m i * m j * (x i * g i j) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  have e2 : ∑ i, m i * (x i * ∑ j, m j * g i j) = -∑ i, ∑ j, m i * m j * (x j * g i j) := by
    rw [e1, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ ↦ by rw [hg j i]; ring
  have e3 : ∑ i, ∑ j, m i * m j * ((x j - x i) * g i j)
      = (∑ i, ∑ j, m i * m j * (x j * g i j)) - ∑ i, ∑ j, m i * m j * (x i * g i j) := by
    simp only [← sum_sub_distrib, mul_sub, sub_mul]
  rw [e3]; linarith

namespace RealCrossing

variable {o k l : B} {t : ℝ} {X : B → ℝ} (h : RealCrossing m s q v a o t X)
  (hI : ∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r))
  (hcard : 5 ≤ Fintype.card B)
include h hI hcard

/-- The spin of the line is not zero at a crossing. -/
theorem spin_ne_zero {w d : ℝ} (hβ : ∀ i, i ≠ o → (v t i).im - (v t o).im = w * (X i - X o) + d)
    (h0 : w = 0 → Aff o X fun i ↦ d * ker (X i - X o)) : w ≠ 0 := by
  intro hw
  have hX := h.injective
  have hm := h.solution.positive
  have hd : d = 0 := by
    by_contra hd
    obtain ⟨A, C, hA⟩ := h0 hw
    have hx : ∀ i ∈ univ.erase o, X i - X o ≠ 0 := fun i hi ↦
      sub_ne_zero.2 fun e ↦ (mem_erase.1 hi).1 (hX e)
    have := kernel_card_le (T := univ.erase o) (u := fun i ↦ (X i - X o)⁻¹)
      (A := (A + C * X o) / d) (B := C / d)
      (fun i _ j _ hij e ↦ hij (hX (by have := inv_injective e; linarith)))
      (fun i hi ↦ inv_ne_zero (hx i hi)) (fun i hi ↦ by
        have h1 := hA i (mem_erase.1 hi).1
        have h2 := hx i hi
        rw [abs_inv]
        change ker (X i - X o) * _ = _
        have h3 : ker (X i - X o) = (A + C * X i) / d := by field_simp; linarith
        rw [h3]; field_simp; ring)
    rw [card_erase_of_mem (mem_univ o), card_univ] at this
    omega
  have hβ0 : ∀ i, (v t i).im = (v t o).im := fun i ↦ by
    rcases eq_or_ne i o with rfl | hi
    · rfl
    · have := hβ i hi; rw [hw, hd] at this; linarith
  have e1 := power_one h.solution hI h.mem
  have hτ : ∀ i, (jerk m (q t) (v t) i).im = 0 := fun i ↦ by
    rw [(h.jerk_parts i).2]
    exact sum_eq_zero fun j _ ↦ by simp only [hβ0]; ring
  have e2 : 0 ≤ pairing m (v t) (jerk m (q t) (v t)) := by
    rw [pairing_re_im]
    simp only [hτ, (h.jerk_parts _).1, mul_zero, add_zero, jerkRe]
    rw [pair_sum_skew (fun i j ↦ -2 * ((v t j).re - (v t i).re) * ker (X j - X i))
      (fun i j ↦ by rw [← neg_sub (X j) (X i), ker_neg]; ring)]
    have : ∑ i, ∑ j, m i * m j * (((v t j).re - (v t i).re)
        * (-2 * ((v t j).re - (v t i).re) * ker (X j - X i))) ≤ 0 := by
      refine sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ ?_
      have h1 := hm i; have h2 := hm j; have h3 := ker_nonneg (X j - X i)
      have h4 := sq_nonneg ((v t j).re - (v t i).re)
      have : 0 ≤ m i * m j * (((v t j).re - (v t i).re) ^ 2 * ker (X j - X i)) := by positivity
      nlinarith
    linarith
  rw [pairing_self] at e1
  have e3 : inertia m (a t) = 0 := le_antisymm (by linarith) (inertia_nonneg hm _)
  have e4 : ∀ i, a t i = 0 := eq_zero_of_inertia hm e3
  have e5 := pairing_position_force (h.solution.equation t h.mem)
  have e6 : pairing m (q t) (a t) = 0 := by simp [pairing, e4]
  have e7 : 0 < potential m (q t) := by
    rw [← speed_eq_potential h.solution hI h.mem]
    refine (inertia_nonneg hm _).lt_of_ne fun e ↦ ?_
    obtain ⟨x, y, hxy⟩ : ∃ x y : B, x ≠ y := Fintype.exists_pair_of_one_lt_card (by omega)
    have h1 : potential m (q t) = 0 := by linarith
    have hnn : ∀ i j, 0 ≤ m i * m j * ‖q t j - q t i‖⁻¹ := fun i j ↦ by
      have := hm i; have := hm j; positivity
    have h2 : ∑ i, ∑ j, m i * m j * ‖q t j - q t i‖⁻¹ = 0 := by
      unfold potential at h1; linarith
    have h3 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hnn i j).1 h2 x (mem_univ x)
    have h4 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn x j).1 h3 y (mem_univ y)
    have h5 := norm_pos_iff.2 (h.solution.gap_ne h.mem hxy.symm)
    have := hm x; have := hm y
    have : 0 < m x * m y * ‖q t y - q t x‖⁻¹ := by positivity
    linarith
  linarith

end RealCrossing

end Saari
