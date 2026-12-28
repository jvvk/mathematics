import LeanProofs.TwoValued.Counter.Model

/-!
# A two-valued matrix group that does not embed (MathOverflow 516032)

There is a group of real `64 × 64` matrices, all entries `±1/4`, that embeds in `S_m` exactly when `m ≥ 96`. In particular it
does not embed in `S_64`.

The group is `K` (all real `16 × 16` matrices permuting the 96 vectors `R`). With a `64 × 16` matrix `U` whose rows lie in `R`
and a `16 × 64` matrix `V` whose columns pair to `±4` with every vector of `R`, chosen so that `V U = 16`, the map
`g ↦ U g V / 16` is multiplicative and injective.
-/

open Matrix

namespace TwoValued.Counter

/-- The four row seeds, as members of `R`. -/
def useed : Fin 4 → Fin 3 × X × ZMod 2
  | 0 => (0, 0, 0)
  | 1 => (2, 0, 0)
  | 2 => (2, 0, 0)
  | 3 => (2, (0, 1, 0, 0), 0)

/-- The exponents of the four column seeds. -/
def vseed : Fin 4 → X → ZMod 2
  | 0, (a, b, c, d) => a * b + a * d + b * c
  | 1, (a, b, c, d) => a * b + a * c + b * c + b * d
  | 2, (a, b, c, d) => a * b + a * d + b * c + b * d + a + 1
  | 3, (a, b, c, d) => a * c + a * d + b * c + c * d + b

/-- The label of the translation and modulation numbered `(p, q, r, s)`. -/
def lab (k : X) : X × X := ((k.1, k.2.1, 0, k.2.2.1), (0, 0, k.2.2.2, 0))

/-- `U`, over the integers. -/
def UZ (i : Fin 4 × X) (x : X) : ℤ := sg (br (lab i.2).2 x) * rv (useed i.1) (x + (lab i.2).1)

/-- `V`, over the integers. -/
def VZ (x : X) (j : Fin 4 × X) : ℤ := sg (br (lab j.2).2 x) * sg (vseed j.1 (x + (lab j.2).1))

theorem VU_int : ∀ x y : X, ∑ i, VZ x i * UZ i y = if x = y then 16 else 0 := by decide +kernel

theorem UZ_mem : ∀ i, ∃ k, ∀ x, UZ i x = rv k x := by decide +kernel

theorem pair_int : ∀ k j, (∑ x, rv k x * VZ x j) = 4 ∨ (∑ x, rv k x * VZ x j) = -4 := by decide +kernel

/-- `U`. -/
noncomputable def U : Matrix (Fin 4 × X) X ℝ := fun i x ↦ (UZ i x : ℝ)

/-- `V`. -/
noncomputable def V : Matrix X (Fin 4 × X) ℝ := fun x j ↦ (VZ x j : ℝ)

theorem VU : V * U = (16 : ℝ) • 1 := by
  ext x y
  have := VU_int x y
  simp only [Matrix.mul_apply, V, U, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact_mod_cast this

theorem card_index : Fintype.card (Fin 64) = Fintype.card (Fin 4 × X) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]

/-- Numbering of the rows. -/
noncomputable def num : Fin 64 ≃ Fin 4 × X := Fintype.equivOfCardEq card_index

/-- The `64 × 64` matrices. -/
noncomputable def rho (g : K) : Matrix (Fin 64) (Fin 64) ℝ := ((1 / 16 : ℝ) • (U * g.1.val * V)).submatrix num num

theorem twoValued : IsTwoValued rho (-(1 / 4)) (1 / 4) where
  mul g k := by
    rw [rho, rho, rho, Matrix.submatrix_mul_equiv]
    congr 1
    have : U * g.1.val * V * (U * k.1.val * V) = (16 : ℝ) • (U * (g * k).1.val * V) := by
      calc _ = U * g.1.val * (V * U) * (k.1.val * V) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [VU, val_mul]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul]
    norm_num
  inj g k h := by
    have h1 : (1 / 16 : ℝ) • (U * g.1.val * V) = (1 / 16 : ℝ) • (U * k.1.val * V) := by
      ext i j
      simpa [rho] using congrFun (congrFun h (num.symm i)) (num.symm j)
    have h2 : ∀ g : K, V * ((1 / 16 : ℝ) • (U * g.1.val * V)) * U = (16 : ℝ) • g.1.val := fun g ↦ by
      calc _ = (1 / 16 : ℝ) • ((V * U) * g.1.val * (V * U)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [VU]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]; norm_num
    have h3 := h2 g
    rw [h1, h2 k] at h3
    exact ext' (smul_right_injective _ (by norm_num : (16 : ℝ) ≠ 0) h3.symm)
  val g i j := by
    obtain ⟨k, hk⟩ := UZ_mem (num i)
    have hr : U (num i) ∈ R := ⟨k, funext fun x ↦ by simp only [U, hk x]⟩
    obtain ⟨k', hk'⟩ := g.2.1 _ hr
    have e : rho g i j = 1 / 16 * ((∑ x, rv k' x * VZ x (num j) : ℤ) : ℝ) := by
      change 1 / 16 * ((U (num i) ᵥ* g.1.val) ⬝ᵥ fun x ↦ V x (num j)) = _
      rw [← hk']
      simp only [dotProduct, V]
      push_cast; rfl
    rw [e]
    rcases pair_int k' (num j) with h | h <;> rw [h] <;> norm_num

end TwoValued.Counter

namespace TwoValued

/-- **The counterexample.** A group of real `64 × 64` matrices with all entries `±1/4` whose least faithful permutation degree is
96. -/
theorem exists_group_degree_96 : ∃ (G : Type) (_ : Group G) (φ : G → Matrix (Fin 64) (Fin 64) ℝ),
    (∀ g h, φ (g * h) = φ g * φ h) ∧ Function.Injective φ ∧ (∀ g i j, φ g i j = -(1 / 4) ∨ φ g i j = 1 / 4) ∧
      ∀ m, (∃ f : G →* Equiv.Perm (Fin m), Function.Injective f) ↔ 96 ≤ m :=
  ⟨Counter.K, inferInstance, Counter.rho, Counter.twoValued.mul, Counter.twoValued.inj, Counter.twoValued.val, fun _ ↦
    ⟨fun h ↦ not_lt.1 fun hm ↦ Counter.not_embeds hm h, Counter.embeds⟩⟩

/-- The answer to MathOverflow 516032 is no. -/
theorem not_forall_embeds : ¬ ∀ (n : ℕ), 2 ≤ n → ∀ (G : Type) (_ : Group G) (φ : G → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ),
    IsTwoValued φ a b → EmbedsInSym G n := fun h ↦
  Counter.not_embeds (by norm_num) (h 64 (by norm_num) _ _ _ _ _ Counter.twoValued)

end TwoValued
