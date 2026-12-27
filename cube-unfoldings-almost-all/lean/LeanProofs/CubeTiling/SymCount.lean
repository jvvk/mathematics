import LeanProofs.CubeTiling.FixedTrees
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Counting the symmetries of the cube by their cycles (Section 12)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {opp : V → V} {γ : Equiv.Perm V}

theorem mem_moved {v : V} : v ∈ moved γ ↔ γ v ≠ v := by simp [moved]

theorem fxd_card : #(fxd γ) + #(moved γ) = Fintype.card V := by
  unfold fxd moved
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem moved_card : #(mv2 γ) + #(mv3 γ) = #(moved γ) := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mv2, mv3, moved, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact fun e => h (by rw [e, e])
    · intro h; by_cases h' : γ (γ v) = v
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr h'
  · rw [Finset.disjoint_left]
    intro v h h'
    exact (mem_filter.1 h').2 (mem_filter.1 h).2.2

/-- An involution moves twice as many points as it has cycles of length two. -/
theorem inv_card (h : ∀ v, γ (γ v) = v) : #(moved γ) = 2 * #(reps γ) := by
  apply le_antisymm
  · have : moved γ ⊆ reps γ ∪ (reps γ).image γ := by
      intro v hv
      rw [mem_moved] at hv
      obtain ⟨i, hi⟩ := (crep_same (γ := γ) v).exists_nat_pow_eq
      have h2 : ∀ i : ℕ, (γ ^ i) (crep γ v) = crep γ v ∨ (γ ^ i) (crep γ v) = γ (crep γ v) := by
        intro i
        induction i with
        | zero => exact Or.inl rfl
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with e | e
          · exact Or.inr (by rw [e])
          · exact Or.inl (by rw [e, h])
      rcases h2 i with e | e
      · rw [hi] at e; exact mem_union_left _ (e ▸ crep_mem hv)
      · rw [hi] at e; exact mem_union_right _ (mem_image.2 ⟨_, crep_mem hv, e.symm⟩)
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    have := Finset.card_image_le (s := reps γ) (f := γ)
    omega
  · have h1 := reps_card (γ := γ)
    have h2 := moved_card (γ := γ)
    have h3 : #(mv3 γ) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv; exact (mem_filter.1 hv).2 (h v)
    omega

/-- The invariant colourings with `i` marked fixed points. -/
theorem count_x (i : ℕ) :
    #((univ : Finset (V → Bool)).filter fun x => (∀ v, x (γ v) = x v) ∧ #((fxd γ).filter fun v => x v) = i) =
      (#(fxd γ)).choose i * 2 ^ #(reps γ) := by
  rw [← Finset.card_powersetCard, ← Finset.card_powerset, ← Finset.card_product]
  refine Finset.card_bij (fun x _ => ((fxd γ).filter fun v => x v, (reps γ).filter fun v => x v)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨-, -, h⟩ := mem_filter.1 hx
    exact mem_product.2 ⟨mem_powersetCard.2 ⟨Finset.filter_subset _ _, h⟩, mem_powerset.2 (Finset.filter_subset _ _)⟩
  · intro x hx x' hx' e
    obtain ⟨-, h, -⟩ := mem_filter.1 hx
    obtain ⟨-, h', -⟩ := mem_filter.1 hx'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    funext v
    by_cases hv : γ v = v
    · have := Finset.ext_iff.1 e1 v
      simp only [mem_filter, mem_fxd.2 hv, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · refine eqv_ext (δ := id) h h' (fun r hr => ?_) hv
      have := Finset.ext_iff.1 e2 r
      simp only [mem_filter, hr, true_and] at this
      exact Bool.eq_iff_iff.2 this
  · rintro ⟨A, B⟩ h
    obtain ⟨hA, hB⟩ := mem_product.1 h
    obtain ⟨hA, hi⟩ := mem_powersetCard.1 hA
    have hB := mem_powerset.1 hB
    dsimp only at hA hB hi
    let x : V → Bool := fun v => if γ v = v then decide (v ∈ A) else decide (crep γ v ∈ B)
    have e1 : (fxd γ).filter (fun v => x v) = A := by
      ext v
      simp only [mem_filter, mem_fxd]
      constructor
      · rintro ⟨h1, h2⟩; simpa [x, h1] using h2
      · intro h1; have := mem_fxd.1 (hA h1); exact ⟨this, by simp [x, this, h1]⟩
    have e2 : (reps γ).filter (fun v => x v) = B := by
      ext v
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
        simpa [x, h3, h4] using h2
      · intro h1
        obtain ⟨-, h3, h4⟩ := mem_filter.1 (hB h1)
        exact ⟨hB h1, by simp [x, h3, h4, h1]⟩
    refine ⟨x, mem_filter.2 ⟨mem_univ _, fun v => ?_, by rw [e1]; exact hi⟩, Prod.ext e1 e2⟩
    by_cases hv : γ v = v
    · rw [hv]
    · have hv' : γ (γ v) ≠ γ v := fun e => hv (γ.injective e)
      simp only [x, if_neg hv, if_neg hv', crep_map]

/-- The invariant colourings with `i` marked fixed points. -/
def xs (γ : Equiv.Perm V) (i : ℕ) : Finset (V → Bool) :=
  univ.filter fun x => (∀ v, x (γ v) = x v) ∧ #((fxd γ).filter fun v => x v) = i

theorem mem_xs {i : ℕ} {x : V → Bool} : x ∈ xs γ i ↔ (∀ v, x (γ v) = x v) ∧ #((fxd γ).filter fun v => x v) = i := by
  simp [xs]

theorem card_xs (i : ℕ) : #(xs γ i) = (#(fxd γ)).choose i * 2 ^ #(reps γ) := count_x i

/-- The involutions with `j` transpositions. -/
def invs (V : Type) [Fintype V] (j : ℕ) : Finset (Equiv.Perm V) :=
  univ.filter fun π => (∀ v, π (π v) = v) ∧ #(reps π) = j

theorem mem_invs {j : ℕ} {π : Equiv.Perm V} : π ∈ invs V j ↔ (∀ v, π (π v) = v) ∧ #(reps π) = j := by simp [invs]

theorem two_pow_fact (j : ℕ) : 2 ^ j * j.factorial ∣ (2 * j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j),
      Nat.factorial_succ j]
    obtain ⟨c, hc⟩ := ih
    exact ⟨(2 * j + 1) * c, by rw [hc]; ring⟩

theorem count_invs {j : ℕ} (hj : 2 * j ≤ Fintype.card V) :
    #(invs V j) * ((Fintype.card V - 2 * j).factorial * 2 ^ j * j.factorial) = (Fintype.card V).factorial := by
  have hset : invs V j = (univ : Finset (Equiv.Perm V)).filter fun π => π.cycleType = Multiset.replicate j 2 := by
    ext π
    rw [mem_invs, mem_filter]
    have hs : π.support = moved π := by ext v; simp [mem_moved]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨mem_univ _, ?_⟩
      have hp : π ^ 2 = 1 := by ext v; simp [pow_two, h1]
      have hall : ∀ n ∈ π.cycleType, n = 2 := fun n hn => by
        have a := (Equiv.Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one hp)
        have b := Equiv.Perm.two_le_of_mem_cycleType hn
        exact le_antisymm (Nat.le_of_dvd (by norm_num) a) b
      have h3 := Multiset.eq_replicate_card.2 hall
      have h4 := π.sum_cycleType
      rw [h3, Multiset.sum_replicate, smul_eq_mul, hs, inv_card h1, h2] at h4
      rw [h3]; congr 1; omega
    · rintro ⟨-, h⟩
      have h1 : ∀ v, π (π v) = v := by
        have hp : π ^ 2 = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, h]
          exact Multiset.lcm_dvd.2 fun n hn => by rw [Multiset.eq_of_mem_replicate hn]
        intro v
        have := congrArg (fun g : Equiv.Perm V => g v) hp
        simpa [pow_two] using this
      refine ⟨h1, ?_⟩
      have h4 := π.sum_cycleType
      rw [h, Multiset.sum_replicate, smul_eq_mul, hs, inv_card h1] at h4
      omega
  have hc := Equiv.Perm.card_of_cycleType (α := V) (Multiset.replicate j 2)
  rw [Multiset.sum_replicate, smul_eq_mul, if_pos ⟨by omega, fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩,
    Multiset.prod_replicate] at hc
  have hprod : ∏ n ∈ (Multiset.replicate j 2).toFinset, ((Multiset.replicate j 2).count n).factorial = j.factorial := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [Multiset.toFinset_replicate, if_neg (by omega), Finset.prod_singleton, Multiset.count_replicate_self]
  rw [hprod, mul_comm j 2] at hc
  rw [hset, show #((univ : Finset (Equiv.Perm V)).filter fun π => π.cycleType = Multiset.replicate j 2) = _ by
    convert hc]
  refine Nat.div_mul_cancel ?_
  have h1 : 2 ^ j * j.factorial ∣ (2 * j).factorial := by
    exact two_pow_fact j
  calc (Fintype.card V - 2 * j).factorial * 2 ^ j * j.factorial
      = 2 ^ j * j.factorial * (Fintype.card V - 2 * j).factorial := by ring
    _ ∣ (2 * j).factorial * (Fintype.card V - 2 * j).factorial := Nat.mul_dvd_mul_right h1 _
    _ ∣ _ := Nat.factorial_mul_factorial_dvd_factorial hj

end CubeTiling
