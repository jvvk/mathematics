import LeanProofs.Commutator84.Labels

/-!
# Labelled cycles of given sizes

For a composition `I = (i_1, …, i_ℓ)` of `n` (`Comp n ℓ`):

* `exists_ref`: some permutation of `[n]` has labelled cycles of sizes `I` (consecutive blocks, each rotated).
* `count_comp` (the count in the proof of Lemma 3): the permutations with labelled cycles of sizes `I` number
  `n! / ∏ i_j`. Proof: every `v ∈ S_n` carries a fixed one, `(π₀, f₀)`, to exactly one `(π, f)` of the same sizes
  (`sum_card_carry`), and each `(π, f)` is reached by `∏ i_j` of them (`card_carry`).
* `sum_subsets` (the choice of `A` on the cycles): a subset `A` is the same as its parts on the labelled cycles, so
  the sets with `|A ∩ C_j| = r_j` number `∏_j C(i_j, r_j)`.
-/

namespace Commutator84

open Finset Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α] {ℓ : ℕ}

/-- The compositions of `n` with `ℓ` parts. -/
def Comp (n ℓ : ℕ) : Finset (Fin ℓ → ℕ) :=
  (Fintype.piFinset fun _ => Icc 1 n).filter fun I => ∑ j, I j = n

lemma mem_Comp {n : ℕ} {I : Fin ℓ → ℕ} : I ∈ Comp n ℓ ↔ (∀ j, 1 ≤ I j ∧ I j ≤ n) ∧ ∑ j, I j = n := by
  simp [Comp, Fintype.mem_piFinset]

omit [DecidableEq α] in
lemma sameCycle_iff_nat {τ : Perm α} {x y : α} : τ.SameCycle x y ↔ ∃ k : ℕ, (τ ^ k) x = y :=
  ⟨SameCycle.exists_nat_pow_eq, fun ⟨k, h⟩ => ⟨k, by simpa [zpow_natCast] using h⟩⟩

omit [DecidableEq α] in
lemma sizes_mem_Comp {π : Perm α} {f : α → Fin ℓ} (hf : IsLab π f) : sizes f ∈ Comp (Fintype.card α) ℓ := by
  rw [mem_Comp]
  refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := hf.1 j
    exact card_pos.2 ⟨x, by simp [fib, hx]⟩
  · exact card_le_univ _
  · rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    rfl

/-- If `v` carries `f` to `f'`, the labelled cycles have the same sizes. -/
lemma sizes_eq_of_mem_carry {π π' : Perm α} {f f' : α → Fin ℓ} {v : Perm α} (hv : v ∈ carry π π' f f') :
    sizes f = sizes f' := by
  simp only [carry, mem_filter, mem_univ, true_and] at hv
  funext j
  unfold sizes
  have : fib f' j = (fib f j).map v.toEmbedding := by
    ext y
    simp only [fib, mem_filter, mem_univ, true_and, mem_map_equiv]
    rw [← hv.2, Equiv.apply_symm_apply]
  rw [this, card_map]

lemma card_carry' {π π' : Perm α} {f f' : α → Fin ℓ} (hf : IsLab π f) (hf' : IsLab π' f') :
    (carry π π' f f').card = if sizes f' = sizes f then ∏ j, sizes f j else 0 := by
  split_ifs with h
  · exact card_carry hf hf' h.symm
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun v hv => h (sizes_eq_of_mem_carry hv).symm

/-- Every `v` is in exactly one of the sets `{v | v π₀ = π v}`. -/
lemma sum_card_conj (π₀ : Perm α) :
    ∑ π : Perm α, (univ.filter fun v : Perm α => v * π₀ = π * v).card = (Fintype.card α).factorial := by
  rw [← Fintype.card_perm, ← card_univ,
    card_eq_sum_card_fiberwise (f := fun v : Perm α => v * π₀ * v⁻¹) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))]
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1; ext v
  simp only [mem_filter, mem_univ, true_and]
  rw [mul_inv_eq_iff_eq_mul]

/-- **The count of labelled permutations.** -/
theorem count_of_ref {π₀ : Perm α} {f₀ : α → Fin ℓ} (h₀ : IsLab π₀ f₀) :
    (∑ π : Perm α, ((labs π ℓ).filter fun f => sizes f = sizes f₀).card) * ∏ j, sizes f₀ j =
      (Fintype.card α).factorial := by
  rw [← sum_card_conj π₀, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← sum_card_carry h₀ π, card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [card_carry' h₀ (mem_labs.1 hf)]
  split_ifs <;> simp

/-! ## A reference: consecutive blocks, each rotated -/

section Ref

variable {I : Fin ℓ → ℕ}

/-- The rotation of each block of `Σ j, Fin (I j)`. -/
def rot (I : Fin ℓ → ℕ) : Perm ((j : Fin ℓ) × Fin (I j)) := Equiv.sigmaCongrRight fun j => finRotate (I j)

lemma rot_pow_apply (k : ℕ) (x : (j : Fin ℓ) × Fin (I j)) :
    (rot I ^ k) x = ⟨x.1, (finRotate (I x.1) ^ k) x.2⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl

lemma sameCycle_finRotate {m : ℕ} (a b : Fin m) : (finRotate m).SameCycle a b := by
  rcases Nat.lt_or_ge m 2 with h | h
  · rw [show a = b from Fin.ext (by omega)]
  · have hs := support_finRotate_of_le h
    exact (isCycle_finRotate_of_le h).sameCycle (mem_support.1 (hs ▸ mem_univ a))
      (mem_support.1 (hs ▸ mem_univ b))

lemma sameCycle_rot (x y : (j : Fin ℓ) × Fin (I j)) : (rot I).SameCycle x y ↔ x.1 = y.1 := by
  rw [sameCycle_iff_nat]
  constructor
  · rintro ⟨k, rfl⟩; rw [rot_pow_apply]
  · obtain ⟨j, a⟩ := x
    obtain ⟨j', b⟩ := y
    rintro (rfl : j = j')
    obtain ⟨k, hk⟩ := sameCycle_iff_nat.1 (sameCycle_finRotate a b)
    exact ⟨k, by rw [rot_pow_apply, hk]⟩

end Ref

omit [DecidableEq α] in
/-- Moving a labelled permutation along a bijection of the points. -/
lemma isLab_permCongr {β : Type*} [Fintype β] (e : β ≃ α) {τ : Perm β} {g : β → Fin ℓ} (hg : IsLab τ g) :
    IsLab (e.permCongr τ) (g ∘ e.symm) := by
  have hpow : ∀ (k : ℕ) x, ((e.permCongr τ) ^ k) x = e ((τ ^ k) (e.symm x)) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, permCongr_apply,
        Equiv.symm_apply_apply]
  refine ⟨hg.1.comp e.symm.surjective, fun x y => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hg.2, sameCycle_iff_nat, sameCycle_iff_nat]
  refine exists_congr fun k => ?_
  rw [hpow]
  exact ⟨fun h => by rw [h, e.apply_symm_apply], fun h => by rw [← h, e.symm_apply_apply]⟩

/-- **A reference.** Every composition of `n` is the sizes of a labelled permutation of `[n]`. -/
theorem exists_ref {n : ℕ} {I : Fin ℓ → ℕ} (hI : I ∈ Comp n ℓ) :
    ∃ (π₀ : Perm (Fin n)) (f₀ : Fin n → Fin ℓ), IsLab π₀ f₀ ∧ sizes f₀ = I := by
  rw [mem_Comp] at hI
  let e : ((j : Fin ℓ) × Fin (I j)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hI.2)
  have hlab : IsLab (rot I) (fun x : (j : Fin ℓ) × Fin (I j) => x.1) :=
    ⟨fun j => ⟨⟨j, ⟨0, hI.1 j |>.1⟩⟩, rfl⟩, fun x y => (sameCycle_rot x y).symm⟩
  refine ⟨e.permCongr (rot I), _, isLab_permCongr e hlab, ?_⟩
  funext j
  unfold sizes fib
  have : (univ.filter fun x : Fin n => (e.symm x).1 = j) =
      (univ : Finset (Fin (I j))).map ⟨fun a => e ⟨j, a⟩, fun a b h => by simpa using e.injective h⟩ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hx
      refine ⟨hx ▸ (e.symm x).2, ?_⟩
      subst hx
      show e ⟨(e.symm x).1, (e.symm x).2⟩ = x
      rw [Sigma.eta]; exact e.apply_symm_apply x
    · rintro ⟨a, rfl⟩
      show (e.symm (e ⟨j, a⟩)).1 = j
      rw [e.symm_apply_apply]
  simp only [Function.comp_apply]
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- **The count of labelled permutations of `[n]` with cycle sizes `I`**: `n! / ∏ i_j`. -/
theorem count_comp {n : ℕ} {I : Fin ℓ → ℕ} (hI : I ∈ Comp n ℓ) :
    (∑ π : Perm (Fin n), ((labs π ℓ).filter fun f => sizes f = I).card) * ∏ j, I j = n.factorial := by
  obtain ⟨π₀, f₀, h₀, hs⟩ := exists_ref hI
  have := count_of_ref h₀
  rw [hs, Fintype.card_fin] at this
  exact this

/-! ## Subsets on labelled cycles -/

/-- **The choice of `A`.** The sets `A` with `|A ∩ C_j| = r_j` number `∏_j C(i_j, r_j)`. -/
theorem card_profile (f : α → Fin ℓ) (r : Fin ℓ → ℕ) :
    (univ.filter fun A : Finset α => (fun j => (A ∩ fib f j).card) = r).card = ∏ j, (sizes f j).choose (r j) := by
  simp only [sizes, ← card_powersetCard]
  rw [← Fintype.card_piFinset]
  have key : ∀ (S : Fin ℓ → Finset α), (∀ j, S j ⊆ fib f j) → ∀ j,
      (univ.filter fun x => x ∈ S (f x)) ∩ fib f j = S j := by
    intro S hS j
    ext x
    simp only [mem_inter, mem_filter, mem_univ, true_and, fib]
    constructor
    · rintro ⟨h, rfl⟩; exact h
    · intro h
      have := hS j h
      simp only [fib, mem_filter, mem_univ, true_and] at this
      exact ⟨this ▸ h, this⟩
  refine Finset.card_bij' (fun A _ j => A ∩ fib f j) (fun S _ => univ.filter fun x => x ∈ S (f x)) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    simp only [Fintype.mem_piFinset, mem_powersetCard]
    exact fun j => ⟨inter_subset_right, congrFun hA j⟩
  · intro S hS
    simp only [Fintype.mem_piFinset, mem_powersetCard] at hS
    simp only [mem_filter, mem_univ, true_and]
    funext j
    rw [key S (fun j => (hS j).1) j, (hS j).2]
  · intro A _
    ext x; simp [fib]
  · intro S hS
    simp only [Fintype.mem_piFinset, mem_powersetCard] at hS
    funext j
    exact key S (fun j => (hS j).1) j

/-- Summing over the sets `A` by their profile on the labelled cycles. -/
theorem sum_subsets (f : α → Fin ℓ) (N : ℕ) (hN : Fintype.card α ≤ N) (F : (Fin ℓ → ℕ) → ℚ) :
    ∑ A : Finset α, F (fun j => (A ∩ fib f j).card) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin ℓ => range (N + 1)), (∏ j, ((sizes f j).choose (r j) : ℚ)) * F r := by
  have H : ((univ : Finset (Finset α)) : Set (Finset α)).MapsTo (fun A j => (A ∩ fib f j).card)
      (Fintype.piFinset fun _ : Fin ℓ => range (N + 1)) := by
    intro A _
    simp only [mem_coe, Fintype.mem_piFinset, mem_range]
    exact fun j => Nat.lt_succ_of_le ((card_le_univ _).trans hN)
  rw [← Finset.sum_fiberwise_of_maps_to H]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl fun A hA => by rw [(mem_filter.1 hA).2], sum_const, nsmul_eq_mul, card_profile]
  push_cast; ring

end Commutator84
