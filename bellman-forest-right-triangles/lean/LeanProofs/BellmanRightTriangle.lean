/-
Generic lemmas behind the certificates of "Bellman's lost-in-a-forest problem for every right triangle".

1. `fits_iff`: the support test for the open right triangle with legs `a`, `b` (vertices `0`, `a`, `b i`). A rotated
   compact nonempty set has a translate inside it exactly when the weighted support sum `Hab a b θ K` is below `a b`.
   The weighted normals `b (-1,0)`, `a (0,-1)`, `(b, a)` sum to zero, so translations cancel. This generalises
   `SupportTest.lean` (the 30-60-90 case `a = √3`, `b = 1`).
2. `sine_interp`: a sinusoid `A cos u + B sin u` that is at least one at both ends of an interval of length less than
   `π` is at least one on the whole interval (the gap step of every escape certificate).
3. `mass_le_length`: summation by parts. If every prefix sum of the forces `F 0, ..., F (n-1)` has norm at most one,
   then `∑ F i ⬝ x i ≤ ∑ ‖x i - x (i+1)‖` whenever `x n = 0` (the projection lemma's length bound, finite form).
-/
import Mathlib

open Complex Set Finset

noncomputable section

namespace Bellman.RightTriangle

/-- Supremum of `f` over `K`. -/
def supp (K : Set ℂ) (f : ℂ → ℝ) : ℝ := sSup (f '' K)

/-- Weighted support sum of `exp(θ i) • K` against the three normals of the triangle with legs `a`, `b`. -/
def Hab (a b θ : ℝ) (K : Set ℂ) : ℝ :=
  b * supp K (fun z => -(exp (θ * I) * z).re) + a * supp K (fun z => -(exp (θ * I) * z).im) +
    supp K (fun z => b * (exp (θ * I) * z).re + a * (exp (θ * I) * z).im)

/-- Interior of the right triangle with vertices `0`, `a`, `b i`. -/
def tri (a b : ℝ) : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ b * z.re + a * z.im < a * b}

lemma le_supp {K : Set ℂ} {f : ℂ → ℝ} (hK : IsCompact K) (hf : Continuous f) {z : ℂ} (hz : z ∈ K) :
    f z ≤ supp K f :=
  le_csSup (hK.image hf).bddAbove (mem_image_of_mem f hz)

lemma supp_mem {K : Set ℂ} {f : ℂ → ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hf : Continuous f) :
    ∃ z ∈ K, f z = supp K f := by
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
  refine ⟨z, hz, le_antisymm (le_supp hK hf hz) ?_⟩
  exact csSup_le (hne.image f) (by rintro _ ⟨w, hw, rfl⟩; exact hmax hw)

private lemma cont1 (θ : ℝ) : Continuous fun z : ℂ => -(exp (θ * I) * z).re := by fun_prop
private lemma cont2 (θ : ℝ) : Continuous fun z : ℂ => -(exp (θ * I) * z).im := by fun_prop
private lemma cont3 (a b θ : ℝ) :
    Continuous fun z : ℂ => b * (exp (θ * I) * z).re + a * (exp (θ * I) * z).im := by fun_prop

/-- The support test for the right triangle with legs `a, b > 0`. -/
theorem fits_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hne : K.Nonempty) :
    (∃ t : ℂ, ∀ z ∈ K, exp (θ * I) * z + t ∈ tri a b) ↔ Hab a b θ K < a * b := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨z1, hz1, e1⟩ := supp_mem hK hne (cont1 θ)
    obtain ⟨z2, hz2, e2⟩ := supp_mem hK hne (cont2 θ)
    obtain ⟨z3, hz3, e3⟩ := supp_mem hK hne (cont3 a b θ)
    have a1 := (ht z1 hz1).1
    have a2 := (ht z2 hz2).2.1
    have a3 := (ht z3 hz3).2.2
    simp only [add_re, add_im] at a1 a2 a3
    unfold Hab
    rw [← e1, ← e2, ← e3]
    nlinarith [mul_pos hb (show 0 < (exp (θ * I) * z1).re + t.re from a1),
      mul_pos ha (show 0 < (exp (θ * I) * z2).im + t.im from a2)]
  · intro hH
    set p := supp K (fun z => -(exp (θ * I) * z).re)
    set r := supp K (fun z => -(exp (θ * I) * z).im)
    set w := supp K (fun z => b * (exp (θ * I) * z).re + a * (exp (θ * I) * z).im)
    have hH' : b * p + a * r + w < a * b := hH
    set δ := a * b - (b * p + a * r + w)
    have hδ : 0 < δ := by simp only [δ]; linarith
    refine ⟨⟨p + δ / (3 * b), r + δ / (3 * a)⟩, fun z hz => ?_⟩
    have l1 := le_supp hK (cont1 θ) hz
    have l2 := le_supp hK (cont2 θ) hz
    have l3 := le_supp hK (cont3 a b θ) hz
    have hs1 : b * (δ / (3 * b)) = δ / 3 := by field_simp
    have hs2 : a * (δ / (3 * a)) = δ / 3 := by field_simp
    refine ⟨?_, ?_, ?_⟩ <;> simp only [add_re, add_im]
    · have : 0 < δ / (3 * b) := by positivity
      linarith
    · have : 0 < δ / (3 * a) := by positivity
      linarith
    · have e : b * ((exp (θ * I) * z).re + (p + δ / (3 * b))) + a * ((exp (θ * I) * z).im + (r + δ / (3 * a)))
          = (b * (exp (θ * I) * z).re + a * (exp (θ * I) * z).im) + b * p + a * r + 2 * (δ / 3) := by
        rw [mul_add, mul_add, mul_add, mul_add, hs1, hs2]; ring
      rw [e]
      simp only [δ] at *
      linarith

/-- Sine interpolation: for `f u = A cos u + B sin u`, `a ≤ u ≤ b`, `0 < b - a < π`,
`sin (b - a) f u = sin (b - u) f a + sin (u - a) f b`. -/
lemma sinusoid_interp (A B a b u : ℝ) :
    Real.sin (b - a) * (A * Real.cos u + B * Real.sin u) =
      Real.sin (b - u) * (A * Real.cos a + B * Real.sin a) +
        Real.sin (u - a) * (A * Real.cos b + B * Real.sin b) := by
  simp only [Real.sin_sub]
  ring

/-- `sin x + sin y ≥ sin (x + y)` for `x, y ≥ 0`, `x + y ≤ π`. -/
lemma sin_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ Real.pi) :
    Real.sin (x + y) ≤ Real.sin x + Real.sin y := by
  have sx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have sy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
  rw [Real.sin_add]
  have := Real.cos_le_one x
  have := Real.cos_le_one y
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one y) sx, mul_le_mul_of_nonneg_left (Real.cos_le_one x) sy]

/-- The gap step of the escape certificates. -/
theorem sine_interp {A B a b u : ℝ} (hab : 0 < b - a) (hpi : b - a < Real.pi) (hu0 : a ≤ u) (hu1 : u ≤ b)
    (ha : 1 ≤ A * Real.cos a + B * Real.sin a) (hb : 1 ≤ A * Real.cos b + B * Real.sin b) :
    1 ≤ A * Real.cos u + B * Real.sin u := by
  have hs : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi hab hpi
  have s1 : 0 ≤ Real.sin (b - u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ Real.sin (u - a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsum : Real.sin (b - a) ≤ Real.sin (b - u) + Real.sin (u - a) := by
    have := sin_add_le (x := b - u) (y := u - a) (by linarith) (by linarith) (by linarith)
    rwa [show b - u + (u - a) = b - a by ring] at this
  have key := sinusoid_interp A B a b u
  by_contra h'
  have h := not_le.mp h'
  have : Real.sin (b - a) * (A * Real.cos u + B * Real.sin u) < Real.sin (b - a) * 1 :=
    mul_lt_mul_of_pos_left h hs
  nlinarith [mul_le_mul_of_nonneg_left ha s1, mul_le_mul_of_nonneg_left hb s2]

/-- Summation by parts: with `x n = 0` and every prefix force sum of norm at most one, the weighted support sum is at
most the length of the polygon `x 0, ..., x n`. -/
theorem mass_le_length {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (F x : ℕ → E)
    (hx : x n = 0) (hF : ∀ i < n, ‖∑ j ∈ range (i + 1), F j‖ ≤ 1) :
    ∑ i ∈ range n, inner ℝ (F i) (x i) ≤ ∑ i ∈ range n, ‖x i - x (i + 1)‖ := by
  -- Abel: ∑_{i<n} F i ⬝ x i = ∑_{i<n} S i ⬝ (x i - x (i+1)) with S i = ∑_{j ≤ i} F j, since x n = 0
  have abel : ∀ m ≤ n, ∑ i ∈ range m, inner ℝ (F i) (x i) =
      ∑ i ∈ range m, inner ℝ (∑ j ∈ range (i + 1), F j) (x i - x (i + 1)) +
        inner ℝ (∑ j ∈ range m, F j) (x m) := by
    intro m _
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih (by omega), sum_range_succ (fun i => inner ℝ _ _), sum_range_succ F]
      simp only [inner_add_left, inner_sub_right]
      ring
  rw [abel n le_rfl, hx, inner_zero_right, add_zero]
  refine sum_le_sum fun i hi => ?_
  have hi' : i < n := mem_range.mp hi
  calc inner ℝ (∑ j ∈ range (i + 1), F j) (x i - x (i + 1))
      ≤ ‖∑ j ∈ range (i + 1), F j‖ * ‖x i - x (i + 1)‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖x i - x (i + 1)‖ := mul_le_mul_of_nonneg_right (hF i hi') (norm_nonneg _)
    _ = ‖x i - x (i + 1)‖ := one_mul _

end Bellman.RightTriangle
