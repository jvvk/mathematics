import LeanProofs.Stembridge.Count

/-!
# From marked objects to cycle types

The charging argument counts marked objects through minimal periods. Here the marked sums are
converted to Mathlib's `Equiv.Perm.cycleType`: a permutation of cycle type `(n)` has exactly `n`
points of minimal period `n`, and one of cycle type `(a, b)` with `a ≠ b`, both at least `2`, has
exactly `a` points of period `a` and `b` of period `b`; any other permutation has no marked copy.
(For `b = 1` Mathlib's `cycleType` omits fixed points, so the cycle-type form is stated for
`b ≥ 2`; the charging theorem itself holds for `b ≥ 1`.)
-/

open Finset Function Equiv

namespace Stembridge2Row

variable {n : ℕ}

/-- The minimal period of a moved point is the length of its cycle. -/
lemma minimalPeriod_eq_card (τ : Perm (Fin n)) {z : Fin n} (hz : τ z ≠ z) :
    minimalPeriod τ z = #(τ.cycleOf z).support := by
  have hc := Perm.isCycle_cycleOf τ hz
  have hcz : τ.cycleOf z z ≠ z := by rwa [Perm.cycleOf_apply_self]
  have key : ∀ k, IsPeriodicPt τ k z ↔ orderOf (τ.cycleOf z) ∣ k := by
    intro k
    rw [orderOf_dvd_iff_pow_eq_one, hc.pow_eq_one_iff' hcz, Perm.cycleOf_pow_apply_self]
    show τ^[k] z = z ↔ (τ ^ k) z = z
    rw [Perm.coe_pow]
  rw [← hc.orderOf]
  apply Nat.dvd_antisymm
  · exact isPeriodicPt_iff_minimalPeriod_dvd.1 ((key _).2 dvd_rfl)
  · exact (key _).1 (isPeriodicPt_minimalPeriod τ z)

lemma minimalPeriod_mem_cycleType (τ : Perm (Fin n)) {z : Fin n} (hz : τ z ≠ z) :
    minimalPeriod τ z ∈ τ.cycleType := by
  rw [minimalPeriod_eq_card τ hz, Perm.cycleType_def]
  exact Multiset.mem_map_of_mem _
    (Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 hz))

lemma moved_of_minimalPeriod (τ : Perm (Fin n)) {z : Fin n} {k : ℕ} (hk : 2 ≤ k)
    (h : minimalPeriod τ z = k) : τ z ≠ z := fun hfix ↦ by
  have := minimalPeriod_eq_one_iff_isFixedPt.2 hfix
  omega

/-- If `k ≥ 2` occurs once in the cycle type, exactly `k` points have minimal period `k`. -/
lemma card_minimalPeriod_eq (τ : Perm (Fin n)) {k : ℕ} (hk : 2 ≤ k)
    (hcount : Multiset.count k τ.cycleType = 1) :
    #{z : Fin n | minimalPeriod τ z = k} = k := by
  classical
  have hmem : k ∈ τ.cycleType := Multiset.count_pos.1 (by omega)
  rw [Perm.cycleType_def] at hmem hcount
  obtain ⟨c, hc, hck⟩ := Multiset.mem_map.1 hmem
  have hc' : c ∈ τ.cycleFactorsFinset := hc
  simp only [comp_apply] at hck
  suffices hset : (univ.filter fun z : Fin n ↦ minimalPeriod τ z = k) = c.support by
    rw [hset, hck]
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hz
    have hmove := moved_of_minimalPeriod τ hk hz
    have hc2 : τ.cycleOf z ∈ τ.cycleFactorsFinset :=
      Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 hmove)
    have hck2 : #(τ.cycleOf z).support = k := by rw [← minimalPeriod_eq_card τ hmove, hz]
    by_cases heq : τ.cycleOf z = c
    · rw [← heq, Perm.mem_support_cycleOf_iff]
      exact ⟨Perm.SameCycle.refl _ _, Perm.mem_support.2 hmove⟩
    · exfalso
      rw [Multiset.count_map] at hcount
      have hsub : ({c, τ.cycleOf z} : Finset (Perm (Fin n))) ⊆
          τ.cycleFactorsFinset.filter fun p ↦ k = #p.support := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact mem_filter.2 ⟨hc', hck.symm⟩
        · exact mem_filter.2 ⟨hc2, hck2.symm⟩
      have h2 := card_le_card hsub
      rw [card_pair (Ne.symm heq)] at h2
      have : (Multiset.filter (fun p ↦ k = #p.support) τ.cycleFactorsFinset.val) =
          (τ.cycleFactorsFinset.filter fun p ↦ k = #p.support).val := rfl
      simp only [comp_apply] at hcount
      rw [this, card_val] at hcount
      omega
  · intro hz
    have heq := Perm.cycle_is_cycleOf hz hc'
    have hmove : τ z ≠ z := Perm.mem_support.1 (Perm.mem_cycleFactorsFinset_support_le hc' hz)
    rw [minimalPeriod_eq_card τ hmove, ← heq, hck]

/-- If two distinct values `a, b ≥ 2` with `a + b = n` occur in the cycle type, it is `{a, b}`. -/
lemma cycleType_eq_pair (τ : Perm (Fin n)) {a b : ℕ} (hab : a ≠ b) (hn : a + b = n)
    (ha : a ∈ τ.cycleType) (hb : b ∈ τ.cycleType) : τ.cycleType = {a, b} := by
  have hle : ({a, b} : Multiset ℕ) ≤ τ.cycleType := by
    rw [Multiset.le_iff_subset (by simp [hab])]
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.1 hle
  have hsum := Perm.sum_cycleType_le τ
  rw [hr, Fintype.card_fin] at hsum
  simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
    Multiset.sum_singleton] at hsum
  have hr0 : r = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
    have h2 := Perm.two_le_of_mem_cycleType (σ := τ) (by rw [hr]; exact Multiset.mem_add.2 (Or.inr hx))
    have := Multiset.le_sum_of_mem hx
    omega
  rw [hr, hr0, add_zero]

/-- Marked `n`-cycles. -/
theorem sum_sources (hn : 2 ≤ n) (f : Perm (Fin n) → ℝ) :
    ∑ p : Perm (Fin n) × Fin n, (if IsSource p.1 p.2 then f p.1 else 0) =
      n * ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) ↦ σ.cycleType = {n}), f σ := by
  classical
  rw [Fintype.sum_prod_type, sum_filter, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← sum_filter]
  dsimp only
  rw [sum_const, nsmul_eq_mul]
  by_cases hσ : σ.cycleType = {n}
  · rw [if_pos hσ]
    congr 1
    have := card_minimalPeriod_eq σ hn (k := n) (by rw [hσ]; simp)
    simp only [IsSource]
    exact_mod_cast this
  · rw [if_neg hσ, mul_zero]
    suffices h : (univ.filter fun i : Fin n ↦ IsSource σ i) = ∅ by simp [h]
    refine filter_eq_empty_iff.2 fun i _ hi ↦ hσ ?_
    have hmove := moved_of_minimalPeriod σ hn hi
    have hmem := minimalPeriod_mem_cycleType σ hmove
    rw [hi] at hmem
    exact Perm.cycleType_of_card_le_mem_cycleType_add_two (by simp) hmem

/-- Marked permutations of cycle type `(a, b)`. -/
theorem sum_targets {a b : ℕ} (hs : Shape a b n) (hb2 : 2 ≤ b) (f : Perm (Fin n) → ℝ) :
    ∑ q : Perm (Fin n) × Fin n × Fin n,
        (if IsTarget a b q.1 q.2.1 q.2.2 then f q.1 else 0) =
      (a * b : ℕ) * ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) ↦ σ.cycleType = {a, b}), f σ := by
  classical
  have hab : a ≠ b := (Nat.ne_of_lt hs.hba).symm
  have ha2 : 2 ≤ a := by have := hs.hba; omega
  rw [Fintype.sum_prod_type, sum_filter, mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  have hcount : #{q : Fin n × Fin n | IsTarget a b τ q.1 q.2} =
      #{u : Fin n | minimalPeriod τ u = a} * #{v : Fin n | minimalPeriod τ v = b} := by
    rw [← card_product, ← filter_product, univ_product_univ]
    congr 1
  have hinner : ∑ q : Fin n × Fin n, (if IsTarget a b τ q.1 q.2 then f τ else 0) =
      #{q : Fin n × Fin n | IsTarget a b τ q.1 q.2} * f τ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [show (∑ x : Fin n × Fin n, if IsTarget a b (τ, x).1 (τ, x).2.1 (τ, x).2.2 then f (τ, x).1
      else 0) = ∑ q : Fin n × Fin n, (if IsTarget a b τ q.1 q.2 then f τ else 0) from rfl,
    hinner, hcount]
  by_cases hτ : τ.cycleType = {a, b}
  · rw [if_pos hτ, card_minimalPeriod_eq τ ha2 (by rw [hτ]; simp [hab]),
      card_minimalPeriod_eq τ hb2 (by rw [hτ]; simp [hab.symm])]
  · rw [if_neg hτ, mul_zero]
    by_cases hA : ∃ u : Fin n, minimalPeriod τ u = a
    · by_cases hB : ∃ v : Fin n, minimalPeriod τ v = b
      · exfalso
        obtain ⟨u, hu⟩ := hA
        obtain ⟨v, hv⟩ := hB
        have h1 := minimalPeriod_mem_cycleType τ (moved_of_minimalPeriod τ ha2 hu)
        have h2 := minimalPeriod_mem_cycleType τ (moved_of_minimalPeriod τ hb2 hv)
        rw [hu] at h1; rw [hv] at h2
        exact hτ (cycleType_eq_pair τ hab hs.hn h1 h2)
      · push Not at hB
        rw [filter_eq_empty_iff.2 fun v _ ↦ hB v]; simp
    · push Not at hA
      rw [filter_eq_empty_iff.2 fun u _ ↦ hA u]; simp

end Stembridge2Row
