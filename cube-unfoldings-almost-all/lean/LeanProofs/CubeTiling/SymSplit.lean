import LeanProofs.CubeTiling.SymCount

/-!
# Involutions and longer cycles among the symmetries (Section 12)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset
open scoped Classical

/-! ### Splitting off the long cycles -/

section Split
variable {V : Type} [Fintype V] {opp : V → V} {γ : Equiv.Perm V}

theorem exists_part (hopp : IsPairing opp) (hγ : γ ∈ syms opp) (S : Finset V) (h : ∀ v, γ v ∈ S ↔ v ∈ S)
    (ho : ∀ v ∈ S, opp v ∈ S) : ∃ τ ∈ syms opp, ∀ v, τ v = if v ∈ S then γ v else v := by
  have ht : ∀ v, Equiv.Perm.ofSubtype (γ.subtypePerm (p := fun v => v ∈ S) h) v = if v ∈ S then γ v else v := by
    intro v
    by_cases hv : v ∈ S
    · rw [if_pos hv, Equiv.Perm.ofSubtype_apply_of_mem _ hv]; rfl
    · rw [if_neg hv, Equiv.Perm.ofSubtype_apply_of_not_mem _ hv]
  refine ⟨_, mem_syms.2 fun v => ?_, ht⟩
  rw [ht, ht]
  by_cases hv : v ∈ S
  · rw [if_pos hv, if_pos (ho v hv), mem_syms.1 hγ]
  · rw [if_neg hv, if_neg fun h' => hv (by rw [← hopp.invol v]; exact ho _ h')]

theorem exists_split_sym (hopp : IsPairing opp) (hγ : γ ∈ syms opp) : ∃ τ ρ : Equiv.Perm V, τ ∈ syms opp ∧
    ρ ∈ syms opp ∧ (∀ v, τ (τ v) = v) ∧ moved τ = mv2 γ ∧ moved ρ = mv3 γ ∧ τ * ρ = γ := by
  have hs := mem_syms.1 hγ
  have hi : Function.Injective opp := fun a b h => by rw [← hopp.invol a, h, hopp.invol]
  have h2 : ∀ v, v ∈ mv2 γ ↔ γ v ≠ v ∧ γ (γ v) = v := fun v => by simp [mv2]
  have h3 : ∀ v, v ∈ mv3 γ ↔ γ (γ v) ≠ v := fun v => by simp [mv3]
  have a2 : ∀ v, γ v ∈ mv2 γ ↔ v ∈ mv2 γ := fun v => by
    rw [h2, h2, γ.injective.eq_iff, γ.injective.ne_iff]
  have a3 : ∀ v, γ v ∈ mv3 γ ↔ v ∈ mv3 γ := fun v => by rw [h3, h3, γ.injective.ne_iff]
  obtain ⟨τ, t1, t2⟩ := exists_part hopp hγ (mv2 γ) a2 fun v hv => by
    rw [h2] at hv ⊢; rw [hs, hs, hi.eq_iff, hi.ne_iff]; exact hv
  obtain ⟨ρ, r1, r2⟩ := exists_part hopp hγ (mv3 γ) a3 fun v hv => by
    rw [h3] at hv ⊢; rw [hs, hs, hi.ne_iff]; exact hv
  refine ⟨τ, ρ, t1, r1, fun v => ?_, ?_, ?_, ?_⟩
  · by_cases hv : v ∈ mv2 γ
    · rw [t2 v, if_pos hv, t2, if_pos ((a2 v).2 hv)]; exact ((h2 v).1 hv).2
    · rw [t2 v, if_neg hv, t2, if_neg hv]
  · ext v
    rw [mem_moved, t2]
    by_cases hv : v ∈ mv2 γ
    · rw [if_pos hv]; exact ⟨fun _ => hv, fun _ => ((h2 v).1 hv).1⟩
    · rw [if_neg hv]; exact ⟨fun h => absurd rfl h, fun h => absurd h hv⟩
  · ext v
    rw [mem_moved, r2]
    by_cases hv : v ∈ mv3 γ
    · rw [if_pos hv]; exact ⟨fun _ => hv, fun _ e => (h3 v).1 hv (by rw [e, e])⟩
    · rw [if_neg hv]; exact ⟨fun h => absurd rfl h, fun h => absurd h hv⟩
  · ext v
    rw [Equiv.Perm.mul_apply, r2]
    by_cases hv : v ∈ mv3 γ
    · rw [if_pos hv, t2, if_neg]
      intro h; exact (h3 _).1 ((a3 v).2 hv) ((h2 _).1 h).2
    · rw [if_neg hv, t2]
      by_cases hv' : v ∈ mv2 γ
      · rw [if_pos hv']
      · rw [if_neg hv']
        by_contra hne
        exact hv' ((h2 v).2 ⟨fun e => hne e.symm, by by_contra h; exact hv ((h3 v).2 h)⟩)

/-- The symmetries of order at most two. -/
def symInv (opp : V → V) : Finset (Equiv.Perm V) := (syms opp).filter fun γ => ∀ v, γ (γ v) = v

theorem split_sum (hopp : IsPairing opp) (u w : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hw : ∀ n, 0 ≤ w n) :
    ∑ γ ∈ (syms opp).filter (fun γ => ¬ ∀ v, γ (γ v) = v), u #(mv2 γ) * w #(mv3 γ) ≤
      (∑ τ ∈ symInv opp, u #(moved τ)) * ∑ ρ ∈ (syms opp).filter (fun ρ => #(moved ρ) ≠ 0), w #(moved ρ) := by
  have hex : ∀ γ : Equiv.Perm V, ∃ p : Equiv.Perm V × Equiv.Perm V, γ ∈ syms opp → p.1 ∈ syms opp ∧
      p.2 ∈ syms opp ∧ (∀ v, p.1 (p.1 v) = v) ∧ moved p.1 = mv2 γ ∧ moved p.2 = mv3 γ ∧ p.1 * p.2 = γ := fun γ => by
    by_cases h : γ ∈ syms opp
    · obtain ⟨τ, ρ, h'⟩ := exists_split_sym hopp h; exact ⟨(τ, ρ), fun _ => h'⟩
    · exact ⟨(1, 1), fun h' => absurd h' h⟩
  choose Φ hΦ using hex
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have e1 : ∀ γ ∈ (syms opp).filter (fun γ => ¬ ∀ v, γ (γ v) = v), u #(mv2 γ) * w #(mv3 γ) =
      (fun p : Equiv.Perm V × Equiv.Perm V => u #(moved p.1) * w #(moved p.2)) (Φ γ) := fun γ hγ => by
    obtain ⟨-, -, -, a, b, -⟩ := hΦ γ (mem_filter.1 hγ).1
    dsimp only; rw [a, b]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_image (g := Φ)
    (f := fun p : Equiv.Perm V × Equiv.Perm V => u #(moved p.1) * w #(moved p.2))]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => mul_nonneg (hu _) (hw _)
    intro p hp
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hγ
    obtain ⟨a, b, c, -, e, -⟩ := hΦ γ h1
    refine mem_product.2 ⟨mem_filter.2 ⟨a, c⟩, mem_filter.2 ⟨b, ?_⟩⟩
    rw [e]; intro h0
    apply h2; intro v
    by_contra hne
    exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h0) v (mem_filter.2 ⟨mem_univ _, hne⟩)
  · intro γ hγ γ' hγ' e
    rw [← (hΦ γ (mem_filter.1 (mem_coe.1 hγ)).1).2.2.2.2.2, ← (hΦ γ' (mem_filter.1 (mem_coe.1 hγ')).1).2.2.2.2.2, e]

end Split

/-! ### Symmetries of the cube by the number of moved coordinates -/

variable {d : ℕ}

abbrev Dat (d : ℕ) := (Fin d → Bool) × Equiv.Perm (Fin d)

/-- The coordinates that `sg z` changes. -/
def mcoord (z : Dat d) : Finset (Fin d) := univ.filter fun i => z.2 i ≠ i ∨ z.1 i = true

theorem moved_sg (z : Dat d) : #(moved (sg z)) = 2 * #(mcoord z) := by
  have : moved (sg z) = (mcoord z ×ˢ (univ : Finset Bool) : Finset (Fin d × Bool)) := by
    ext v
    obtain ⟨i, c⟩ := v
    refine Iff.trans (mem_moved (γ := sg z) (v := ((i, c) : Facet d))) ?_
    refine Iff.trans ?_ (mem_product (s := mcoord z) (t := univ) (p := (i, c))).symm
    simp only [mcoord, mem_filter, mem_univ, true_and, and_true]
    have : (sg z (i, c) = (i, c)) ↔ z.2 i = i ∧ z.1 i = false := by
      have e1 : sg z (i, c) = (z.2 i, xor c (z.1 i)) := rfl
      rw [e1]
      refine Prod.ext_iff.trans (and_congr Iff.rfl ?_)
      show xor c (z.1 i) = c ↔ _
      cases c <;> cases z.1 i <;> simp
    refine (not_congr this).trans ?_
    cases z.1 i <;> simp
  rw [this]
  refine (Finset.card_product (mcoord z) (univ : Finset Bool)).trans ?_
  simp [mul_comm]

theorem count_moved (b : ℕ) :
    #((syms (facetOpp (d := d))).filter fun ρ => #(moved ρ) = 2 * b) ≤ (2 * d) ^ b := by
  have h1 : (syms (facetOpp (d := d))).filter (fun ρ => #(moved ρ) = 2 * b) ⊆
      ((univ : Finset (Dat d)).filter fun z => #(mcoord z) = b).image sg := by
    intro ρ hρ
    obtain ⟨a, h⟩ := mem_filter.1 hρ
    obtain ⟨z, rfl⟩ := exists_sg a
    rw [moved_sg] at h
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, by omega⟩)
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  have h2 : ((univ : Finset (Dat d)).filter fun z => #(mcoord z) = b) ⊆
      (powersetCard b (univ : Finset (Fin d))).biUnion fun A => (univ.filter fun x : Fin d → Bool => ∀ i ∉ A, x i = false) ×ˢ
        (univ : Finset (Equiv.Perm {i // i ∈ A})).image fun e => Equiv.Perm.ofSubtype e := by
    intro z hz
    refine mem_biUnion.2 ⟨mcoord z, mem_powersetCard.2 ⟨Finset.subset_univ _, (mem_filter.1 hz).2⟩, ?_⟩
    have hout : ∀ i ∉ mcoord z, z.2 i = i ∧ z.1 i = false := fun i hi => by
      simpa [mcoord] using hi
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun i hi => (hout i hi).2⟩, ?_⟩
    have h3 : ∀ i, z.2 i ∈ mcoord z ↔ i ∈ mcoord z := by
      have h4 : ∀ i, i ∉ mcoord z → z.2 i ∉ mcoord z := fun i hi => by rw [(hout i hi).1]; exact hi
      intro i
      constructor
      · intro h; by_contra h'; exact h4 i h' h
      · intro h; by_contra h'
        have := (hout _ h').1
        have h5 := z.2.injective this
        rw [h5] at h'; exact h' h
    refine mem_image.2 ⟨z.2.subtypePerm (p := fun i => i ∈ mcoord z) h3, mem_univ _, ?_⟩
    ext i
    by_cases hi : i ∈ mcoord z
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]; rfl
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, (hout i hi).1]
  refine (Finset.card_le_card h2).trans (Finset.card_biUnion_le.trans ?_)
  have h3 : ∀ A ∈ powersetCard b (univ : Finset (Fin d)),
      #((univ.filter fun x : Fin d → Bool => ∀ i ∉ A, x i = false) ×ˢ
        (univ : Finset (Equiv.Perm {i // i ∈ A})).image fun e => Equiv.Perm.ofSubtype e) ≤ 2 ^ b * b.factorial := by
    intro A hA
    have hA := (mem_powersetCard.1 hA).2
    rw [Finset.card_product]
    refine Nat.mul_le_mul ?_ ?_
    · rw [← hA, ← Finset.card_powerset]
      refine Finset.card_le_card_of_injOn (fun x => A.filter fun i => x i = true)
        (fun x _ => mem_coe.2 (mem_powerset.2 (Finset.filter_subset _ _))) ?_
      intro x hx x' hx' e
      funext i
      by_cases hi : i ∈ A
      · have := Finset.ext_iff.1 e i
        simp only [mem_filter, hi, true_and] at this
        exact Bool.eq_iff_iff.2 this
      · rw [(mem_filter.1 (mem_coe.1 hx)).2 i hi, (mem_filter.1 (mem_coe.1 hx')).2 i hi]
    · refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hA]
  refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_pow]
  calc d.choose b * (2 ^ b * b.factorial) = 2 ^ b * (b.factorial * d.choose b) := by ring
    _ = 2 ^ b * d.descFactorial b := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

/-- Coordinate involutions with `i` flipped coordinates and `j` exchanged pairs. -/
def dcls (d i j : ℕ) : Finset (Dat d) := univ.filter fun z =>
  z.2 ∈ invs (Fin d) j ∧ (∀ v, z.1 (z.2 v) = z.1 v) ∧ #((fxd z.2).filter fun v => z.1 v) = i

theorem mem_dcls {i j : ℕ} {z : Dat d} : z ∈ dcls d i j ↔
    z.2 ∈ invs (Fin d) j ∧ (∀ v, z.1 (z.2 v) = z.1 v) ∧ #((fxd z.2).filter fun v => z.1 v) = i := by simp [dcls]

theorem sg_invol {z : Dat d} : (∀ v, sg z (sg z v) = v) ↔ (∀ i, z.2 (z.2 i) = i) ∧ ∀ i, z.1 (z.2 i) = z.1 i := by
  have : ∀ i c, sg z (sg z (i, c)) = (i, c) ↔ z.2 (z.2 i) = i ∧ z.1 (z.2 i) = z.1 i := by
    intro i c
    have e1 : sg z (sg z (i, c)) = (z.2 (z.2 i), xor (xor c (z.1 i)) (z.1 (z.2 i))) := rfl
    rw [e1]
    refine Prod.ext_iff.trans (and_congr Iff.rfl ?_)
    show xor (xor c (z.1 i)) (z.1 (z.2 i)) = c ↔ _
    cases c <;> cases z.1 i <;> cases z.1 (z.2 i) <;> simp
  constructor
  · intro h; exact ⟨fun i => ((this i false).1 (h _)).1, fun i => ((this i false).1 (h _)).2⟩
  · rintro ⟨h1, h2⟩ ⟨i, c⟩; exact (this i c).2 ⟨h1 i, h2 i⟩

theorem dcls_coord {i j : ℕ} {z : Dat d} (h : z ∈ dcls d i j) : #(mcoord z) = 2 * j + i := by
  obtain ⟨h1, h2, h3⟩ := mem_dcls.1 h
  obtain ⟨h4, h5⟩ := mem_invs.1 h1
  have : mcoord z = moved z.2 ∪ (fxd z.2).filter fun v => z.1 v := by
    ext v; simp only [mcoord, mem_union, mem_filter, mem_univ, true_and, mem_moved, mem_fxd]; tauto
  rw [this, Finset.card_union_of_disjoint, inv_card h4, h5, h3]
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact mem_moved.1 hv (mem_fxd.1 (mem_filter.1 hv').1)

theorem dcls_empty {i j : ℕ} (h : d < 2 * j + i) : dcls d i j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  have h1 := dcls_coord hz
  have h2 := Finset.card_le_univ (mcoord z)
  rw [Fintype.card_fin] at h2; omega

theorem dcls_card {i j : ℕ} (h : 2 * j + i ≤ d) :
    #(dcls d i j) * (i.factorial * j.factorial) = d.descFactorial (2 * j + i) := by
  have h1 : #(dcls d i j) = #(invs (Fin d) j) * ((d - 2 * j).choose i * 2 ^ j) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := invs (Fin d) j)
      fun z hz => mem_coe.2 (mem_dcls.1 (mem_coe.1 hz)).1]
    rw [Finset.sum_const_nat]
    intro π hπ
    have hf : #(fxd π) = d - 2 * j := by
      have := fxd_card (γ := π)
      rw [inv_card (mem_invs.1 hπ).1, (mem_invs.1 hπ).2, Fintype.card_fin] at this; omega
    have := card_xs (γ := π) i
    rw [hf, (mem_invs.1 hπ).2] at this
    rw [← this]
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      obtain ⟨a, rfl⟩ := mem_filter.1 hz
      exact mem_xs.2 (mem_dcls.1 a).2
    · intro z hz z' hz' e
      exact Prod.ext e ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm)
    · intro x hx
      exact ⟨(x, π), mem_filter.2 ⟨mem_dcls.2 ⟨hπ, mem_xs.1 hx⟩, rfl⟩, rfl⟩
  have h2 := count_invs (V := Fin d) (j := j) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h2
  have h3 := Nat.choose_mul_factorial_mul_factorial (n := d - 2 * j) (k := i) (by omega)
  have h4 := Nat.factorial_mul_descFactorial h
  have h5 : 0 < (d - (2 * j + i)).factorial := Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left h5 ?_
  rw [h4, ← h2, h1, ← h3, show d - 2 * j - i = d - (2 * j + i) by omega]
  ring

/-- A sum over all involutions, by type. -/
theorem sum_symInv (f : Equiv.Perm (Facet d) → ℝ) :
    ∑ τ ∈ symInv (facetOpp (d := d)), f τ =
      ∑ p ∈ range (d + 1) ×ˢ range (d + 1), ∑ z ∈ dcls d p.1 p.2, f (sg z) := by
  have h1 : symInv (facetOpp (d := d)) = ((univ : Finset (Dat d)).filter fun z =>
      (∀ i, z.2 (z.2 i) = i) ∧ ∀ i, z.1 (z.2 i) = z.1 i).image sg := by
    ext τ
    rw [symInv, mem_filter, mem_image]
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨z, rfl⟩ := exists_sg a
      exact ⟨z, mem_filter.2 ⟨mem_univ _, sg_invol.1 b⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨sg_mem z, sg_invol.2 (mem_filter.1 hz).2⟩
  rw [h1, Finset.sum_image fun a _ b _ e => sg_inj e]
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (d + 1) ×ˢ range (d + 1))
    (g := fun z : Dat d => (#((fxd z.2).filter fun v => z.1 v), #(reps z.2)))]
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext z
    rw [mem_filter, mem_filter, mem_dcls, mem_invs, Prod.ext_iff]
    simp only [mem_univ, true_and]; tauto
  · intro z _
    refine mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), mem_range.2 (Nat.lt_succ_of_le ?_)⟩
    · have := Finset.card_le_univ ((fxd z.2).filter fun v => z.1 v); rwa [Fintype.card_fin] at this
    · have := Finset.card_le_univ (reps z.2); rwa [Fintype.card_fin] at this

end CubeTiling
