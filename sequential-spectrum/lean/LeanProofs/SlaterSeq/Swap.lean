/-
The swap lemma (Lemma 4.1 of the paper): independent random lengths with largest point probabilities
`p d` are a bijection onto a prescribed set with probability at most `exp (-γ ∑ (1 - p d))`.
Stated by counting outcomes of uniform choices from finite rows.
-/
import Mathlib

namespace SlaterSeq

open Finset

section Cycles

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A permutation has at most `(|D| + number of fixed points) / 2` cycles, fixed points included. -/
lemma two_mul_orbits_le (π : Equiv.Perm D) :
    2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) ≤
      Fintype.card D + #{d | π d = d} := by
  classical
  let _ := Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid π))
  rw [Nat.card_eq_fintype_card]
  let q : D → Quotient (Equiv.Perm.SameCycle.setoid π) := Quotient.mk _
  have h1 : Fintype.card D = ∑ c, #{d | q d = c} := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_coe.2 (mem_univ _))
  have h2 : #{d | π d = d} = ∑ c, #{d ∈ ({d | π d = d} : Finset D) | q d = c} :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_coe.2 (mem_univ _))
  rw [h1, h2, ← Finset.sum_add_distrib, mul_comm, ← Finset.card_univ, ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun c _ ↦ ?_
  obtain ⟨d, rfl⟩ := Quotient.exists_rep c
  by_cases hd : π d = d
  · have a1 : 0 < #{x | q x = q d} := card_pos.2 ⟨d, by simp⟩
    have a2 : 0 < #{x ∈ ({x | π x = x} : Finset D) | q x = q d} := card_pos.2 ⟨d, by simp [hd]⟩
    exact Nat.add_le_add a1 a2
  · have : ({d, π d} : Finset D) ⊆ ({x | q x = q d} : Finset D) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp
      · simp only [mem_filter, mem_univ, true_and]
        exact Quotient.sound (show π.SameCycle (π d) d from ⟨-1, by simp⟩)
    have h := card_le_card this
    rw [card_pair (Ne.symm hd)] at h
    exact h.trans (Nat.le_add_right _ _)

/-- A permutation has at most `2 ^ (number of cycles)` invariant sets. -/
lemma card_invariant_le (π : Equiv.Perm D) :
    #{A : Finset D | ∀ d ∈ A, π d ∈ A} ≤
      2 ^ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) := by
  classical
  let _ := Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid π))
  rw [Nat.card_eq_fintype_card, ← Fintype.card_finset, ← Finset.card_univ]
  let q : D → Quotient (Equiv.Perm.SameCycle.setoid π) := Quotient.mk _
  refine card_le_card_of_injOn (fun A ↦ A.image q) (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_
  have key : ∀ A : Finset D, (∀ d ∈ A, π d ∈ A) → ∀ d, q d ∈ A.image q → d ∈ A := by
    intro A hA d hd
    obtain ⟨x, hx, hxd⟩ := mem_image.1 hd
    have hs : π.SameCycle x d := Quotient.exact hxd
    obtain ⟨n, -, hn⟩ := hs.exists_pow_eq'
    have : ∀ m : ℕ, (π ^ m) x ∈ A := by
      intro m
      induction m with
      | zero => simpa
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hA _ ih
    exact hn ▸ this n
  intro A hA B hB h
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA hB
  dsimp only at h
  ext d
  exact ⟨fun hd ↦ key B hB d (h ▸ mem_image_of_mem q hd),
    fun hd ↦ key A hA d (h ▸ mem_image_of_mem q hd)⟩

variable {β : Type*} [DecidableEq β]

/-- Swapping two injective lists with the same values on a set of positions keeps the first list
injective for few sets only. -/
lemma card_good_swaps_sq_le (a b : D → β) (ha : Function.Injective a) (hb : Function.Injective b)
    (him : univ.image a = univ.image b) :
    #{A : Finset D | Function.Injective (A.piecewise b a)} ^ 2 ≤
      2 ^ (Fintype.card D + #{d | a d = b d}) := by
  classical
  have hex : ∀ d, ∃ e, a e = b d := fun d ↦ by
    have : b d ∈ univ.image a := him ▸ mem_image_of_mem b (mem_univ d)
    simpa using this
  choose π hπ using hex
  have hπi : Function.Injective π := fun x y h ↦ hb (by rw [← hπ x, ← hπ y, h])
  let σ : Equiv.Perm D := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπi)
  have hσ : ∀ d, a (σ d) = b d := hπ
  have h1 : #{A : Finset D | Function.Injective (A.piecewise b a)} ≤
      #{A : Finset D | ∀ d ∈ A, σ d ∈ A} := by
    refine card_le_card fun A hA ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    intro d hd
    by_contra hn
    have : A.piecewise b a d = A.piecewise b a (σ d) := by
      rw [piecewise_eq_of_mem _ _ _ hd, piecewise_eq_of_notMem _ _ _ hn, hσ]
    exact hn (hA this ▸ hd)
  have h2 : #{d | σ d = d} = #{d | a d = b d} := by
    congr 1; ext d
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← hσ d, h], fun h ↦ ha (by rw [hσ d, h])⟩
  calc _ ≤ (2 ^ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) ^ 2 :=
        Nat.pow_le_pow_left (h1.trans (card_invariant_le σ)) 2
    _ = 2 ^ (2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
        rw [← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (h2 ▸ two_mul_orbits_le σ)

/-- The same bound when both lists must stay injective with values `W`, for arbitrary `a`, `b`. -/
lemma card_good_swaps_sq_le' (a b : D → β) (W : Finset β) :
    #{A : Finset D | (Function.Injective (A.piecewise b a) ∧ univ.image (A.piecewise b a) = W) ∧
      Function.Injective (A.piecewise a b) ∧ univ.image (A.piecewise a b) = W} ^ 2 ≤
      2 ^ (Fintype.card D + #{d | a d = b d}) := by
  classical
  set 𝒢 := ({A : Finset D | (Function.Injective (A.piecewise b a) ∧
    univ.image (A.piecewise b a) = W) ∧
      Function.Injective (A.piecewise a b) ∧ univ.image (A.piecewise a b) = W} : Finset _) with h𝒢
  rcases 𝒢.eq_empty_or_nonempty with h0 | ⟨A₀, hA₀⟩
  · rw [h0]; simp
  obtain ⟨⟨i1, w1⟩, i2, w2⟩ := (mem_filter.1 hA₀).2
  have h := card_good_swaps_sq_le _ _ i1 i2 (w1.trans w2.symm)
  have hs : #{d | A₀.piecewise b a d = A₀.piecewise a b d} = #{d | a d = b d} := by
    congr 1; ext d
    by_cases hd : d ∈ A₀ <;> simp [hd, eq_comm]
  rw [hs] at h
  refine (Nat.pow_le_pow_left ?_ 2).trans h
  refine card_le_card_of_injOn (fun A ↦ symmDiff A A₀) ?_ ?_
  · intro A hA
    have hA := (mem_filter.1 (mem_coe.1 hA)).2.1.1
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    convert hA using 1
    ext d
    by_cases h1 : d ∈ A₀ <;> by_cases h2 : d ∈ A <;> simp [Finset.piecewise, mem_symmDiff, h1, h2]
  · intro A _ B _ hAB
    exact symmDiff_left_injective A₀ hAB

end Cycles

section Bound

variable {D : Type*} [Fintype D] [DecidableEq D] {R : D → Type*} [∀ d, Fintype (R d)]
  [∀ d, DecidableEq (R d)] {β : Type*} [DecidableEq β]

/-- The outcome `ω` gives distinct lengths filling `W`. -/
def Fills (l : ∀ d, R d → β) (W : Finset β) (ω : ∀ d, R d) : Prop :=
  Function.Injective (fun d ↦ l d (ω d)) ∧ univ.image (fun d ↦ l d (ω d)) = W

omit [∀ d, DecidableEq (R d)] in
open Classical in
/-- First form of the swap lemma: two independent trials. -/
lemma fills_sq_le_prod (l : ∀ d, R d → β) (W : Finset β) :
    (#{ω | Fills l W ω} : ℝ) ^ 2 ≤
      ∏ d, ∑ r : R d × R d, (if l d r.1 = l d r.2 then (1 : ℝ) else √2⁻¹) := by
  set n := Fintype.card D
  let Both : (∀ d, R d × R d) → Prop :=
    fun P ↦ Fills l W (fun d ↦ (P d).1) ∧ Fills l W (fun d ↦ (P d).2)
  let sw : Finset D → (∀ d, R d × R d) → (∀ d, R d × R d) :=
    fun A P d ↦ if d ∈ A then (P d).swap else P d
  have sw_inv : ∀ A, Function.Involutive (sw A) := fun A P ↦ by
    funext d; by_cases h : d ∈ A <;> simp [sw, h]
  -- two trials
  have h1 : #{ω | Fills l W ω} ^ 2 = #{P | Both P} := by
    rw [sq, ← card_product]
    refine card_bij' (fun p _ d ↦ (p.1 d, p.2 d)) (fun P _ ↦ (fun d ↦ (P d).1, fun d ↦ (P d).2))
      ?_ ?_ ?_ ?_
    · intro p hp; simpa [Both] using hp
    · intro P hP; simpa [Both] using hP
    · intro p _; rfl
    · intro P _; rfl
  -- average over all swaps
  have h2 : 2 ^ n * #{P | Both P} = ∑ P, #{A | Both (sw A P)} := by
    have : ∀ A : Finset D, #{P | Both (sw A P)} = #{P | Both P} := fun A ↦
      card_bij' (fun P _ ↦ sw A P) (fun P _ ↦ sw A P) (by simp) (by simp [sw_inv A _])
        (fun P _ ↦ sw_inv A P) (fun P _ ↦ sw_inv A P)
    calc 2 ^ n * #{P | Both P} = ∑ A : Finset D, #{P | Both (sw A P)} := by
          rw [sum_congr rfl fun A _ ↦ this A, sum_const, card_univ, Fintype.card_finset, smul_eq_mul]
      _ = _ := by simp only [card_filter]; exact sum_comm
  have h3 : ∀ P : ∀ d, R d × R d, (#{A | Both (sw A P)} : ℝ) ≤
      √2 ^ n * √2 ^ #{d | l d (P d).1 = l d (P d).2} := fun P ↦ by
    have h := card_good_swaps_sq_le' (fun d ↦ l d (P d).1) (fun d ↦ l d (P d).2) W
    have e : ∀ A : Finset D, Both (sw A P) ↔
        (Function.Injective (A.piecewise (fun d ↦ l d (P d).2) (fun d ↦ l d (P d).1)) ∧
          univ.image (A.piecewise (fun d ↦ l d (P d).2) (fun d ↦ l d (P d).1)) = W) ∧
        Function.Injective (A.piecewise (fun d ↦ l d (P d).1) (fun d ↦ l d (P d).2)) ∧
          univ.image (A.piecewise (fun d ↦ l d (P d).1) (fun d ↦ l d (P d).2)) = W := fun A ↦ by
      have e1 : (fun d ↦ l d (sw A P d).1) =
          A.piecewise (fun d ↦ l d (P d).2) (fun d ↦ l d (P d).1) := by
        funext d; by_cases h : d ∈ A <;> simp [sw, h]
      have e2 : (fun d ↦ l d (sw A P d).2) =
          A.piecewise (fun d ↦ l d (P d).1) (fun d ↦ l d (P d).2) := by
        funext d; by_cases h : d ∈ A <;> simp [sw, h]
      simp only [Both, Fills, e1, e2]
    have h' : #{A | Both (sw A P)} ^ 2 ≤ 2 ^ (n + #{d | l d (P d).1 = l d (P d).2}) := by
      refine le_trans (le_of_eq ?_) h
      congr 2; ext A; simp only [mem_filter, mem_univ, true_and]; exact e A
    rw [← pow_add]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by norm_num)]
    exact_mod_cast h'
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √2 := by positivity
  have h4 : ∀ P : ∀ d, R d × R d, √2 ^ #{d | l d (P d).1 = l d (P d).2} =
      √2 ^ n * ∏ d, (if l d (P d).1 = l d (P d).2 then (1 : ℝ) else √2⁻¹) := fun P ↦ by
    rw [show √2 ^ n = ∏ _d : D, √2 by simp [n], ← prod_mul_distrib, ← prod_const, prod_filter]
    refine prod_congr rfl fun d _ ↦ ?_
    split_ifs
    · simp
    · rw [Real.sqrt_inv, mul_inv_cancel₀ hs0.ne']
  have h5 : (2 : ℝ) ^ n * #{P | Both P} ≤ 2 ^ n *
      ∑ P : ∀ d, R d × R d, ∏ d, (if l d (P d).1 = l d (P d).2 then (1 : ℝ) else √2⁻¹) := by
    calc (2 : ℝ) ^ n * #{P | Both P} = ∑ P, (#{A | Both (sw A P)} : ℝ) := by exact_mod_cast h2
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun P _ ↦ (h3 P).trans (le_of_eq ?_)
        rw [h4, ← mul_assoc, ← mul_pow, hs]
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  rw [prod_univ_sum, Fintype.piFinset_univ]
  calc (#{ω | Fills l W ω} : ℝ) ^ 2 = #{P | Both P} := by exact_mod_cast h1
    _ ≤ _ := h6

omit [∀ d, DecidableEq (R d)] in
open Classical in
/-- **Swap lemma.** If no value of the length in row `d` is taken by more than a proportion `p d` of
the row, then the proportion of outcomes filling `W` is at most `exp (-γ ∑ (1 - p d))`. -/
theorem swap_lemma (l : ∀ d, R d → β) (W : Finset β) (p : D → ℝ)
    (hp : ∀ d b, (#{r | l d r = b} : ℝ) ≤ p d * Fintype.card (R d)) :
    (#{ω | Fills l W ω} : ℝ) ≤
      Real.exp (-((1 - √2⁻¹) / 2) * ∑ d, (1 - p d)) * Fintype.card (∀ d, R d) := by
  set c : ℝ := 1 - √2⁻¹
  have hc : 0 ≤ c := by
    have : √2⁻¹ ≤ (1 : ℝ) := Real.sqrt_le_one.2 (by norm_num)
    simp only [c]; linarith
  have row : ∀ d, ∑ r : R d × R d, (if l d r.1 = l d r.2 then (1 : ℝ) else √2⁻¹) ≤
      Real.exp (-c * (1 - p d)) * (Fintype.card (R d) : ℝ) ^ 2 := fun d ↦ by
    have e : ∀ r : R d × R d, (if l d r.1 = l d r.2 then (1 : ℝ) else √2⁻¹) =
        (1 - c) + c * (if l d r.1 = l d r.2 then 1 else 0) := fun r ↦ by
      split_ifs <;> simp [c]
    have same : ∑ r : R d × R d, (if l d r.1 = l d r.2 then (1 : ℝ) else 0) ≤
        p d * (Fintype.card (R d) : ℝ) ^ 2 := by
      rw [Fintype.sum_prod_type_right]
      calc _ ≤ ∑ _y : R d, p d * (Fintype.card (R d) : ℝ) := sum_le_sum fun y _ ↦ by
            rw [sum_boole]; exact hp d (l d y)
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    have hx := Real.add_one_le_exp (-c * (1 - p d))
    have := mul_le_mul_of_nonneg_right hx (sq_nonneg (Fintype.card (R d) : ℝ))
    nlinarith [mul_le_mul_of_nonneg_left same hc]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (fills_sq_le_prod l W).trans ?_
  have hprod : ∏ d, ∑ r : R d × R d, (if l d r.1 = l d r.2 then (1 : ℝ) else √2⁻¹) ≤
      ∏ d, Real.exp (-c * (1 - p d)) * (Fintype.card (R d) : ℝ) ^ 2 := by
    gcongr with d _
    exact row d
  refine hprod.trans (le_of_eq ?_)
  rw [prod_mul_distrib, ← Real.exp_sum, prod_pow, mul_pow, ← Real.exp_nat_mul, Fintype.card_pi]
  push_cast
  rw [← mul_sum]
  congr 2
  ring

end Bound

end SlaterSeq
