import LeanProofs.Commutator84.Comps

/-!
# Section 2: from commutators to labelled bipartite unicellular maps

`Fset n` is the solution set `F_n = {(u, v) : u v u⁻¹ v⁻¹ = c}`, `c = (1 2 … n)` (`finRotate n`; Mathlib composes
right to left, as the note does). `BiL n I J` counts the factorisations `c = α β` with the cycles of `α` labelled with
sizes `I` and those of `β` with sizes `J`: the rooted bipartite unicellular maps with labelled vertices.

`labelled` is equation (labelled): `|F_n| = ∑_ℓ (1/ℓ!) ∑_I (∏_j i_j) BiL(I, I)`.

Route: with `α = u` and `β = v u⁻¹ v⁻¹`, a solution is a factorisation `c = α β` and a `v` with `v α⁻¹ v⁻¹ = β`
(`card_F`). Averaging over the `ℓ!` labellings of the cycles of `α` (`sum_labs_div`), each `v` carries the labelling to
exactly one labelling of `β` (`sum_card_carry`), and the `v` carrying one labelling to another of the same sizes
number `∏_j i_j` (`card_carry`, the rotations), as in the note's Section 2.
-/

namespace Commutator84

open Finset Equiv Equiv.Perm

/-- The solution set `F_n`. -/
def Fset (n : ℕ) : Finset (Perm (Fin n) × Perm (Fin n)) :=
  univ.filter fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = finRotate n

/-- Factorisations `c = α β` with labelled cycles: `α` with sizes `I`, `β` with sizes `J`. -/
def BiL (n : ℕ) {ℓ m : ℕ} (I : Fin ℓ → ℕ) (J : Fin m → ℕ) : ℕ :=
  (univ.filter fun q : Perm (Fin n) × Perm (Fin n) × (Fin n → Fin ℓ) × (Fin n → Fin m) =>
    q.1 * q.2.1 = finRotate n ∧ IsLab q.1 q.2.2.1 ∧ sizes q.2.2.1 = I ∧ IsLab q.2.1 q.2.2.2 ∧ sizes q.2.2.2 = J).card

variable {n : ℕ}

/-- A solution is a factorisation `c = α β` with a `v` such that `v α⁻¹ v⁻¹ = β`. -/
lemma card_F (n : ℕ) :
    (Fset n).card = ∑ α : Perm (Fin n), ∑ β : Perm (Fin n),
      if α * β = finRotate n then (univ.filter fun v : Perm (Fin n) => v * α⁻¹ = β * v).card else 0 := by
  rw [Fset, card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h : ∀ β : Perm (Fin n), (if α * β = finRotate n then (univ.filter fun v : Perm (Fin n) =>
      v * α⁻¹ = β * v).card else 0) = ∑ v, if β = v * α⁻¹ * v⁻¹ then (if α * β = finRotate n then 1 else 0) else 0 := by
    intro β
    split_ifs with hc
    · rw [card_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : (v * α⁻¹ = β * v) ↔ β = v * α⁻¹ * v⁻¹ := by rw [eq_mul_inv_iff_mul_eq, eq_comm]
      simp only [this]
    · simp
  rw [Finset.sum_congr rfl fun β _ => h β, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq']
  simp [mul_assoc]

/-- For one factorisation: the `v` with `v α⁻¹ v⁻¹ = β`, averaged over the labellings of `α`. -/
lemma card_conj_eq (α β : Perm (Fin n)) :
    ((univ.filter fun v : Perm (Fin n) => v * α⁻¹ = β * v).card : ℚ) =
      ∑ ℓ ∈ range (n + 1), (1 / ℓ.factorial : ℚ) * ∑ f ∈ labs α ℓ, ∑ g ∈ labs β ℓ,
        if sizes g = sizes f then ∏ j, (sizes f j : ℚ) else 0 := by
  have hav := sum_labs_div α
  rw [Fintype.card_fin] at hav
  set N : ℚ := ((univ.filter fun v : Perm (Fin n) => v * α⁻¹ = β * v).card : ℚ)
  calc N = N * ∑ ℓ ∈ range (n + 1), ((labs α ℓ).card : ℚ) / ℓ.factorial := by rw [hav, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have key : ∀ f ∈ labs α ℓ, N = ∑ g ∈ labs β ℓ, if sizes g = sizes f then ∏ j, (sizes f j : ℚ) else 0 := by
        intro f hf
        have hf' : IsLab α⁻¹ f :=
          ⟨(mem_labs.1 hf).1, fun x y => by rw [sameCycle_inv]; exact (mem_labs.1 hf).2 x y⟩
        simp only [N]
        rw [← sum_card_carry hf' β, Nat.cast_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [card_carry' hf' (mem_labs.1 hg)]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun f hf => (key f hf).symm, sum_const, nsmul_eq_mul]
      ring

lemma BiL_eq {ℓ m : ℕ} (I : Fin ℓ → ℕ) (J : Fin m → ℕ) :
    (BiL n I J : ℚ) = ∑ α : Perm (Fin n), ∑ β : Perm (Fin n), ∑ f : Fin n → Fin ℓ, ∑ g : Fin n → Fin m,
      if α * β = finRotate n ∧ IsLab α f ∧ sizes f = I ∧ IsLab β g ∧ sizes g = J then 1 else 0 := by
  rw [BiL, card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]

/-- One quadruple `(α, β, f, g)`: summing the indicator of `BiL(I, I)` over `I` gives the rotation count. -/
lemma point_eq {ℓ : ℕ} (α β : Perm (Fin n)) (f g : Fin n → Fin ℓ) :
    (if α * β = finRotate n then (if IsLab α f then (if IsLab β g then
      (if sizes g = sizes f then ∏ j, (sizes f j : ℚ) else 0) else 0) else 0) else 0) =
    ∑ I ∈ Comp n ℓ, (∏ j, (I j : ℚ)) *
      (if α * β = finRotate n ∧ IsLab α f ∧ sizes f = I ∧ IsLab β g ∧ sizes g = I then 1 else 0) := by
  by_cases H : α * β = finRotate n ∧ IsLab α f ∧ IsLab β g ∧ sizes g = sizes f
  · obtain ⟨h1, h2, h3, h4⟩ := H
    simp only [h1, h2, h3, h4, ↓reduceIte, true_and, and_self, mul_ite, mul_one, mul_zero]
    have hc := sizes_mem_Comp h2
    rw [Fintype.card_fin] at hc
    rw [Finset.sum_ite_eq]
    simp [hc]
  · rw [Finset.sum_eq_zero]
    · split_ifs <;> first | rfl | exact absurd ⟨‹_›, ‹_›, ‹_›, ‹_›⟩ H
    · intro I _
      refine mul_eq_zero_of_right _ (ite_eq_right_iff.2 fun hI => absurd hI ?_)
      rintro ⟨h1, h2, h3, h4, h5⟩
      exact H ⟨h1, h2, h4, h5.trans h3.symm⟩

/-- For a fixed number of labels `ℓ`. -/
lemma per_ell (ℓ : ℕ) :
    ∑ α : Perm (Fin n), ∑ β : Perm (Fin n), (if α * β = finRotate n then ∑ f ∈ labs α ℓ, ∑ g ∈ labs β ℓ,
        (if sizes g = sizes f then ∏ j, (sizes f j : ℚ) else 0) else 0) =
      ∑ I ∈ Comp n ℓ, (∏ j, (I j : ℚ)) * BiL n I I := by
  simp only [BiL_eq, Finset.mul_sum]
  have hl : ∀ α β : Perm (Fin n), (if α * β = finRotate n then ∑ f ∈ labs α ℓ, ∑ g ∈ labs β ℓ,
      (if sizes g = sizes f then ∏ j, (sizes f j : ℚ) else 0) else 0) =
      ∑ f : Fin n → Fin ℓ, ∑ g : Fin n → Fin ℓ, ∑ I ∈ Comp n ℓ, (∏ j, (I j : ℚ)) *
        (if α * β = finRotate n ∧ IsLab α f ∧ sizes f = I ∧ IsLab β g ∧ sizes g = I then 1 else 0) := by
    intro α β
    simp only [← point_eq]
    split_ifs with h1
    · simp only [labs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    · simp
  simp only [hl]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  conv_rhs => rw [Finset.sum_comm]

/-- **Equation (labelled).** `|F_n| = ∑_ℓ (1/ℓ!) ∑_I (∏_j i_j) BiL(I, I)`. -/
theorem labelled (n : ℕ) :
    ((Fset n).card : ℚ) = ∑ ℓ ∈ range (n + 1), (1 / ℓ.factorial : ℚ) *
      ∑ I ∈ Comp n ℓ, (∏ j, (I j : ℚ)) * BiL n I I := by
  rw [card_F]
  push_cast
  have h : ∀ α β : Perm (Fin n), ((if α * β = finRotate n then
      ((univ.filter fun v : Perm (Fin n) => v * α⁻¹ = β * v).card : ℚ) else 0)) =
      ∑ ℓ ∈ range (n + 1), (1 / ℓ.factorial : ℚ) * (if α * β = finRotate n then ∑ f ∈ labs α ℓ, ∑ g ∈ labs β ℓ,
        (if sizes g = sizes f then ∏ j, (sizes f j : ℚ) else 0) else 0) := by
    intro α β
    split_ifs
    · exact card_conj_eq α β
    · simp
  simp only [h]
  rw [Finset.sum_congr rfl fun α _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← per_ell ℓ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]

end Commutator84
