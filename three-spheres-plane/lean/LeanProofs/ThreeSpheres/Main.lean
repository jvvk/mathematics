/-
Three spheres and a plane (MSE 5097561).

Centres `A = (-1,0,0)`, `C = (1,0,0)`; a point `b` with `|b| = 1` (the point on the middle sphere); random offsets `a`, `c`
with laws invariant under every orthogonal matrix. With `X = A + a - b`, `Y = C + c - b`, `h w = det (X, Y, w)`, the plane
through `A + a`, `b`, `C + c` crosses the open segment `AC` iff `h(A - b) h(C - b) < 0` and misses the closed segment iff
`h(A - b) h(C - b) > 0`. `crossing_eq_missing` proves the two events have the same probability.

Proof (as in the note): `α = A - b` and `γ = C - b` are orthogonal (Thales); the reflection `R` in the plane
perpendicular to `α` fixes `γ` and negates `α`; the map `(a, c) ↦ (-R a, R c)` preserves the law and changes the sign of
`h(α) h(γ)`. The null-set step (for uniform laws on spheres the product is a.s. nonzero) is proved in the note only.
-/
import Mathlib

open Matrix MeasureTheory

noncomputable section

namespace ThreeSpheres

abbrev V := Fin 3 → ℝ

/-- Determinant of three vectors (as rows). -/
def det3 (u v w : V) : ℝ := (Matrix.of ![u, v, w]).det

def A : V := ![-1, 0, 0]
def C : V := ![1, 0, 0]

/-- The sign product: negative iff the plane crosses the open segment, positive iff it misses the closed segment. -/
def S (b : V) (p : V × V) : ℝ :=
  det3 (A + p.1 - b) (C + p.2 - b) (A - b) * det3 (A + p.1 - b) (C + p.2 - b) (C - b)

/-- Thales: `(A - b) ⬝ (C - b) = 0` when `|b| = 1`. -/
lemma thales (b : V) (hb : b ⬝ᵥ b = 1) : (A - b) ⬝ᵥ (C - b) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, A, C, Pi.sub_apply] at hb ⊢
  simp
  nlinarith [hb]

/-- The reflection in the plane perpendicular to `α`. -/
def refl (α : V) : Matrix (Fin 3) (Fin 3) ℝ := 1 + vecMulVec (-(2 / (α ⬝ᵥ α)) • α) α

lemma refl_mulVec (α w : V) : (refl α).mulVec w = w - (2 / (α ⬝ᵥ α) * (α ⬝ᵥ w)) • α := by
  ext i
  fin_cases i <;> simp [refl, vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] <;> ring

lemma refl_self (α : V) (hα : α ⬝ᵥ α ≠ 0) : (refl α).mulVec α = -α := by
  rw [refl_mulVec]; ext i; simp; field_simp; ring

lemma refl_perp (α γ : V) (h : α ⬝ᵥ γ = 0) : (refl α).mulVec γ = γ := by
  rw [refl_mulVec, h]; simp

lemma refl_det (α : V) (hα : α ⬝ᵥ α ≠ 0) : (refl α).det = -1 := by
  unfold refl
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
  rw [dotProduct_smul, smul_eq_mul]
  field_simp
  ring

lemma refl_mul_self (α : V) (hα : α ⬝ᵥ α ≠ 0) : refl α * refl α = 1 := by
  ext i j
  have key : ∀ k : Fin 3, ((refl α * refl α).mulVec (Pi.single j 1)) k = (Pi.single j 1 : V) k := by
    intro k
    rw [← Matrix.mulVec_mulVec]
    rw [refl_mulVec α (Pi.single j 1), refl_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct_sub, dotProduct_smul]
    field_simp
    ring
  have := key i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this

lemma refl_transpose (α : V) : (refl α)ᵀ = refl α := by
  ext i j; simp [refl, vecMulVec, Matrix.one_apply, eq_comm]; ring

lemma refl_orth (α : V) (hα : α ⬝ᵥ α ≠ 0) : refl α ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', refl_transpose]
  exact refl_mul_self α hα

lemma neg_refl_orth (α : V) (hα : α ⬝ᵥ α ≠ 0) : -refl α ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_neg, refl_transpose, neg_mul_neg]
  exact refl_mul_self α hα

/-- `det (M u, M v, M w) = det M * det (u, v, w)`. -/
lemma det3_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (u v w : V) :
    det3 (M.mulVec u) (M.mulVec v) (M.mulVec w) = M.det * det3 u v w := by
  unfold det3
  have : Matrix.of ![M.mulVec u, M.mulVec v, M.mulVec w] = Matrix.of ![u, v, w] * Mᵀ := by
    ext i j; fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [this, Matrix.det_mul, Matrix.det_transpose, mul_comm]

lemma det3_neg_left (u v w : V) : det3 (-u) v w = -det3 u v w := by
  unfold det3; simp [Matrix.det_fin_three]; ring

lemma det3_neg_right (u v w : V) : det3 u v (-w) = -det3 u v w := by
  unfold det3; simp [Matrix.det_fin_three]; ring

/-- The involution `(a, c) ↦ (-R a, R c)` reverses the sign of `S`. -/
lemma S_T (b : V) (hb : b ⬝ᵥ b = 1) (hα : (A - b) ⬝ᵥ (A - b) ≠ 0) (p : V × V) :
    S b ((-refl (A - b)).mulVec p.1, (refl (A - b)).mulVec p.2) = -S b p := by
  set α := A - b
  set R := refl α
  have hγ : C - b = R.mulVec (C - b) := (refl_perp α (C - b) (thales b hb)).symm
  have hRα : R.mulVec α = -α := refl_self α hα
  -- X' = -R X and Y' = R Y
  have hX : A + (-R).mulVec p.1 - b = -R.mulVec (A + p.1 - b) := by
    rw [Matrix.neg_mulVec, show A + p.1 - b = α + p.1 by simp [α]; abel, Matrix.mulVec_add, hRα]
    simp [α]; abel
  have hY : C + R.mulVec p.2 - b = R.mulVec (C + p.2 - b) := by
    rw [show C + p.2 - b = (C - b) + p.2 by abel, Matrix.mulVec_add, ← hγ]; abel
  unfold S
  rw [hX, hY, det3_neg_left, det3_neg_left]
  have e1 : det3 (R.mulVec (A + p.1 - b)) (R.mulVec (C + p.2 - b)) α =
      -(R.det * det3 (A + p.1 - b) (C + p.2 - b) α) := by
    rw [← det3_mulVec, hRα, det3_neg_right]; ring
  have e2 : det3 (R.mulVec (A + p.1 - b)) (R.mulVec (C + p.2 - b)) (C - b) =
      R.det * det3 (A + p.1 - b) (C + p.2 - b) (C - b) := by
    conv_lhs => rw [hγ]
    rw [det3_mulVec]
  rw [e1, e2, refl_det α hα]
  ring

lemma S_continuous (b : V) : Continuous (S b) := by
  unfold S det3
  simp only [Matrix.det_fin_three]
  fun_prop

/-- **Theorem.** For every `b` on the unit sphere and all orthogonally invariant laws of `a` and `c`, the plane crosses
the open segment `AC` with the same probability as it misses the closed segment. -/
theorem crossing_eq_missing (b : V) (hb : b ⬝ᵥ b = 1) (μa μc : Measure V) [SFinite μa] [SFinite μc]
    (ha : ∀ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ, μa.map Q.mulVec = μa)
    (hc : ∀ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ, μc.map Q.mulVec = μc) :
    (μa.prod μc) {p | S b p < 0} = (μa.prod μc) {p | 0 < S b p} := by
  by_cases hα : (A - b) ⬝ᵥ (A - b) = 0
  · -- `b = A`: then `S ≡ 0` and both events are empty
    have h0 : A - b = 0 := by
      have := dotProduct_self_eq_zero.mp hα
      exact this
    have hS : ∀ p, S b p = 0 := by
      intro p; unfold S det3; rw [h0]; simp [Matrix.det_fin_three]
    simp [hS]
  · set R := refl (A - b)
    have mR : Continuous (R.mulVec) := (Matrix.mulVecLin R).continuous_of_finiteDimensional
    have mnR : Continuous ((-R).mulVec) := (Matrix.mulVecLin (-R)).continuous_of_finiteDimensional
    have pa : MeasurePreserving ((-R).mulVec) μa μa :=
      ⟨mnR.measurable, ha _ (neg_refl_orth _ hα)⟩
    have pc : MeasurePreserving (R.mulVec) μc μc := ⟨mR.measurable, hc _ (refl_orth _ hα)⟩
    have hT := pa.prod pc
    have hmeas : MeasurableSet {p : V × V | S b p < 0} :=
      measurableSet_lt (S_continuous b).measurable measurable_const
    rw [← hT.measure_preimage hmeas.nullMeasurableSet]
    congr 1
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map]
    rw [show ((-R).mulVec p.1, R.mulVec p.2) = ((-refl (A - b)).mulVec p.1, (refl (A - b)).mulVec p.2) from rfl,
      S_T b hb hα p]
    constructor <;> intro h <;> linarith

end ThreeSpheres
