import LeanProofs.CubeTiling.Counts4

/-!
# Exact fractional weights (Section 8, first half)

The correction term uses the constant `1 / (M² r⁴)` in place of `1 / |Ω_i|`, which is simpler than in
the text and serves the same purpose.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

/-- An operator within `3/4` of the identity on a subspace, for the supremum norm, is onto there. -/
theorem solve_near_id {ι : Type*} [Fintype ι] (V : Submodule ℝ (ι → ℝ))
    (Λ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hV : ∀ f ∈ V, Λ f ∈ V)
    (hc : ∀ f ∈ V, (∀ w, |f w| ≤ 1) → ∀ z, |Λ f z - f z| ≤ 3 / 4)
    (h : ι → ℝ) (hh : h ∈ V) {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ z, |h z| ≤ δ) :
    ∃ f ∈ V, Λ f = h ∧ ∀ z, |f z| ≤ 4 * δ := by
  have key : ∀ f ∈ V, ∀ C : ℝ, 0 ≤ C → (∀ z, |Λ f z| ≤ C) → ∀ z, |f z| ≤ 4 * C := by
    intro f hf C hC hL z
    have hz : ∀ z, |f z| ≤ ‖f‖ := fun z => norm_le_pi_norm f z
    rcases (norm_nonneg f).eq_or_lt with h0 | h0
    · exact (hz z).trans (by rw [← h0]; positivity)
    have h1 : ∀ z, |Λ f z - f z| ≤ 3 / 4 * ‖f‖ := by
      intro z
      have := hc (‖f‖⁻¹ • f) (V.smul_mem _ hf) (fun w => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0,
          mul_one]
        exact hz w) z
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0] at this
      linarith
    have h2 : ‖f‖ ≤ C + 3 / 4 * ‖f‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
      rw [Real.norm_eq_abs]
      have a := abs_le.1 (h1 z); have b := abs_le.1 (hL z)
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    linarith [hz z]
  let L : V →ₗ[ℝ] V := Λ.restrict hV
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h0
    have h1 : Λ f = 0 := congrArg Subtype.val h0
    ext z
    have := key f hf 0 le_rfl (by simp [h1]) z
    simpa using this
  obtain ⟨⟨f, hf⟩, hfh⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨h, hh⟩
  have h1 : Λ f = h := congrArg Subtype.val hfh
  exact ⟨f, hf, h1, key f hf δ hδ (by rw [h1]; exact hb)⟩

section TLinear

variable {I : ZMod M → ℝ} {A B : ZMod M}

theorem T_add (k : Fin 4) (z : ZMod M) (G H : ZMod M × ZMod M → ℝ) :
    T I A B k z (fun o => G o + H o) = T I A B k z G + T I A B k z H := by
  unfold T; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp

theorem T_mul (k : Fin 4) (z : ZMod M) (c : ℝ) (G : ZMod M × ZMod M → ℝ) :
    T I A B k z (fun o => c * G o) = c * T I A B k z G := by
  unfold T; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp

theorem T_const (k : Fin 4) (z : ZMod M) (c : ℝ) :
    T I A B k z (fun _ => c) = c * T I A B k z fun _ => 1 := by
  rw [← T_mul]; simp

theorem T_sum {ι : Type*} (s : Finset ι) (k : Fin 4) (z : ZMod M) (G : ι → ZMod M × ZMod M → ℝ) :
    T I A B k z (fun o => ∑ j ∈ s, G j o) = ∑ j ∈ s, T I A B k z (G j) := by
  unfold T; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp

theorem T_off (k : Fin 4) {z : ZMod M} (hz : I z = 0) (G : ZMod M × ZMod M → ℝ) :
    T I A B k z G = 0 := by
  refine Finset.sum_eq_zero fun o ho => ?_
  split_ifs with h
  · have := (mem_opts.1 ho).1 k
    rw [h, hz] at this; norm_num at this
  · rfl

theorem sum_T (k : Fin 4) (G : ZMod M × ZMod M → ℝ) :
    ∑ z, T I A B k z G = ∑ o ∈ opts I A B, G o := by
  have := sum_opts_lab I A B k (fun _ => 1) G
  simpa using this.symm

/-- A role takes a given label in at most `M` options. -/
theorem T_le (hI : ∀ z, I (-1 - z) = I z) (k : Fin 4) (z : ZMod M) :
    T I A B k z (fun _ => 1) ≤ M := by
  have h0 : ∀ B, T I A B 0 z (fun _ => 1) ≤ M := fun B => by
    rw [T_zero]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans (by simp [ZMod.card])
    split_ifs <;> norm_num
  have h2 : T I A B 2 z (fun _ => 1) ≤ M := by
    rw [T_two]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans (by simp [ZMod.card])
    split_ifs <;> norm_num
  have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h4 k with rfl | rfl | rfl | rfl
  · exact h0 B
  · rw [T_one hI]; exact h0 _
  · exact h2
  · exact (T_swapPQ (I := I) (A := A) (B := B) 2 z fun _ => 1).trans_le h2

/-- Sum over the options that use the slot of `z`. -/
noncomputable def L (I : ZMod M → ℝ) (A B : ZMod M) (z : ZMod M) (G : ZMod M × ZMod M → ℝ) : ℝ :=
  ∑ k, (T I A B k z G + T I A B k (-1 - z) G)

theorem L_add (z : ZMod M) (G H : ZMod M × ZMod M → ℝ) :
    L I A B z (fun o => G o + H o) = L I A B z G + L I A B z H := by
  unfold L; simp only [T_add, Finset.sum_add_distrib]; ring

theorem L_mul (z : ZMod M) (c : ℝ) (G : ZMod M × ZMod M → ℝ) :
    L I A B z (fun o => c * G o) = c * L I A B z G := by
  unfold L; simp only [T_mul, ← mul_add, Finset.mul_sum]

theorem L_const (z : ZMod M) (c : ℝ) :
    L I A B z (fun _ => c) = c * L I A B z fun _ => 1 := by
  rw [← L_mul]; simp

theorem L_symm (z : ZMod M) (G : ZMod M × ZMod M → ℝ) : L I A B (-1 - z) G = L I A B z G := by
  unfold L
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show -1 - (-1 - z) = z by ring, add_comm]

theorem L_off (hI : ∀ z, I (-1 - z) = I z) {z : ZMod M} (hz : I z = 0)
    (G : ZMod M × ZMod M → ℝ) : L I A B z G = 0 := by
  unfold L
  exact Finset.sum_eq_zero fun k _ => by rw [T_off k hz, T_off k ((hI z).trans hz), add_zero]

theorem sum_reflect (f : ZMod M → ℝ) : ∑ z, f (-1 - z) = ∑ z, f z :=
  Equiv.sum_comp (Equiv.subLeft (-1 : ZMod M)) f

theorem sum_L (G : ZMod M × ZMod M → ℝ) : ∑ z, L I A B z G = 8 * ∑ o ∈ opts I A B, G o := by
  unfold L
  rw [Finset.sum_comm]
  have : ∀ k, ∑ z, (T I A B k z G + T I A B k (-1 - z) G) = 2 * ∑ o ∈ opts I A B, G o := fun k => by
    rw [Finset.sum_add_distrib, sum_reflect fun z => T I A B k z G, sum_T]; ring
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem L_one_mem (hI : ∀ z, I (-1 - z) = I z) (z : ZMod M) :
    0 ≤ L I A B z (fun _ => 1) ∧ L I A B z (fun _ => 1) ≤ 8 * M := by
  unfold L
  refine ⟨Finset.sum_nonneg fun k _ => add_nonneg (T_nonneg _ _) (T_nonneg _ _), ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ (2 * (M : ℝ)) fun k _ => ?_).trans ?_
  · linarith [T_le (I := I) (A := A) (B := B) hI k z, T_le (I := I) (A := A) (B := B) hI k (-1 - z)]
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith

end TLinear

/-- The functions on slots of the set `I`, with sum zero. -/
def slotFun (I : ZMod M → ℝ) : Submodule ℝ (ZMod M → ℝ) where
  carrier := {f | (∀ w, f (-1 - w) = f w) ∧ (∀ w, f w * I w = f w) ∧ ∑ w, f w = 0}
  add_mem' := by
    rintro f g ⟨a, b, c⟩ ⟨a', b', c'⟩
    refine ⟨fun w => by simp [a, a'], fun w => ?_, ?_⟩
    · simp only [Pi.add_apply]; rw [add_mul, b, b']
    · simp [Finset.sum_add_distrib, c, c']
  zero_mem' := by simp
  smul_mem' := by
    rintro t f ⟨a, b, c⟩
    refine ⟨fun w => by simp [a], fun w => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_assoc, b]
    · simp [← Finset.mul_sum, c]

/-- Sum of `f` over the labels of an option. -/
def tot (A B : ZMod M) (f : ZMod M → ℝ) (o : ZMod M × ZMod M) : ℝ := ∑ k, f (lab A B k o)

/-- Its mean over all options. -/
noncomputable def mu (I : ZMod M → ℝ) (A B : ZMod M) (f : ZMod M → ℝ) : ℝ :=
  (∑ o ∈ opts I A B, tot A B f o) / #(opts I A B)

/-- The operator `Λ` of Section 8, with constant weights `c`. -/
noncomputable def Lam (I : ZMod M → ℝ) (J : Finset (Fin m)) (A B : Fin m → ZMod M) (c : ℝ) :
    (ZMod M → ℝ) →ₗ[ℝ] (ZMod M → ℝ) where
  toFun f z := c * ∑ i ∈ J, L I (A i) (B i) z fun o => tot (A i) (B i) f o + -mu I (A i) (B i) f
  map_add' f g := by
    ext z
    simp only [Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← L_add]
    congr 1; ext o
    have : ∀ o, tot (A i) (B i) (f + g) o = tot (A i) (B i) f o + tot (A i) (B i) g o := fun o => by
      simp [tot, Finset.sum_add_distrib]
    simp only [mu, this, Finset.sum_add_distrib, add_div]; ring
  map_smul' t f := by
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm, Finset.mul_sum (a := t)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← L_mul]
    congr 1; ext o
    have : ∀ o, tot (A i) (B i) (t • f) o = t * tot (A i) (B i) f o := fun o => by
      simp [tot, Finset.mul_sum]
    simp only [mu, this, ← Finset.mul_sum, mul_div_assoc]; ring

end CubeTiling
