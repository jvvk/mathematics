import LeanProofs.CubeTiling.PermConc

/-!
# What the random bijection gives (Lemma 5.2), combinatorial part

`n σ z` counts the `i` with `h i (σ i) = z`, where `h i` is injective for each `i` (so that a value
determines `σ i`). It covers both lists `A_i = a_i + b_{σ i}` and `A_i + B_i`.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset Real RandomTree RandomTree.Colour

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]

/-- The number of `i` with `h i (σ i) = z`. -/
def hits (h : Fin m → Fin m → G) (σ : Equiv.Perm (Fin m)) (z : G) : ℕ :=
  #(univ.filter fun i => h i (σ i) = z)

/-- The mean of `F (σ i)` is the plain mean of `F`. -/
theorem mean_perm_apply (hm : 0 < m) (F : Fin m → ℝ) (i : Fin m) :
    mean (unif (Equiv.Perm (Fin m))) (fun σ => F (σ i)) = (∑ j, F j) / m := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h1 : ∀ k, mean (unif (Equiv.Perm (Fin m))) (fun σ => F (σ i)) =
      mean (unif (Equiv.Perm (Fin m))) (fun σ => F (σ k)) := by
    intro k
    rw [← mean_unif_equiv (Equiv.mulRight (Equiv.swap i k)) fun σ => F (σ k)]
    simp
  have h2 : ∑ k, mean (unif (Equiv.Perm (Fin m))) (fun σ => F (σ k)) = ∑ j, F j := by
    rw [← mean_sum]
    have : (fun σ : Equiv.Perm (Fin m) => ∑ k, F (σ k)) = fun _ => ∑ j, F j :=
      funext fun σ => Equiv.sum_comp σ F
    rw [this, constant]
  rw [eq_div_iff hm', ← h2, Finset.sum_congr rfl fun k _ => (h1 k).symm]
  simp [mul_comm]

/-- Exchanging two values of `σ` changes a sum `∑ F i (σ i)` with `0 ≤ F ≤ C` by at most `2 C`. -/
theorem swapLip_sum (F : Fin m → Fin m → ℝ) {C : ℝ} (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ C) :
    SwapLip (fun σ : Equiv.Perm (Fin m) => ∑ i, F i (σ i)) (2 * C) := by
  intro σ i j
  have hC : 0 ≤ C := (hF i i).1.trans (hF i i).2
  rw [← Finset.sum_sub_distrib]
  have hz : ∀ k ∈ (univ : Finset (Fin m)), k ∉ ({i, j} : Finset (Fin m)) →
      F k ((σ * Equiv.swap i j) k) - F k (σ k) = 0 := by
    intro k _ hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ C fun k _ => ?_).trans ?_
  · rw [abs_le]; constructor <;> linarith [(hF k ((σ * Equiv.swap i j) k)).1,
      (hF k ((σ * Equiv.swap i j) k)).2, (hF k (σ k)).1, (hF k (σ k)).2]
  · rw [nsmul_eq_mul]
    have : (#({i, j} : Finset (Fin m)) : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    nlinarith

/-- Tail bound for `∑ F i (σ i)`, `0 ≤ F ≤ C`. -/
theorem sum_perm_tail (hm : 0 < m) (F : Fin m → Fin m → ℝ) {C : ℝ} (hC : 0 < C)
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ C) {b : ℝ} (hb : 0 ≤ b) :
    prob (unif (Equiv.Perm (Fin m)))
      (fun σ => b ≤ |∑ i, F i (σ i) - (∑ i, ∑ j, F i j) / m|) ≤
      2 * exp (-(b ^ 2 / (32 * m * C ^ 2))) := by
  have h := perm_tail hm _ (by positivity : 0 < 2 * C) (swapLip_sum F hF) hb
  have e : mean (unif (Equiv.Perm (Fin m))) (fun σ => ∑ i, F i (σ i)) = (∑ i, ∑ j, F i j) / m := by
    rw [mean_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => mean_perm_apply hm (F i) i
  rw [e] at h
  convert h using 4; ring

theorem hits_eq (h : Fin m → Fin m → G) (σ : Equiv.Perm (Fin m)) (z : G) :
    (hits h σ z : ℝ) = ∑ i, if h i (σ i) = z then (1 : ℝ) else 0 := by
  rw [hits, Finset.card_filter]; push_cast; rfl

/-- Lemma 5.2(1): no value is taken more than `1 + b` times, except with small probability. -/
theorem hits_tail (hm : 0 < m) (h : Fin m → Fin m → G) (hh : ∀ i, Function.Injective (h i))
    (z : G) {b : ℝ} (hb : 0 ≤ b) :
    prob (unif (Equiv.Perm (Fin m))) (fun σ => 1 + b ≤ hits h σ z) ≤
      2 * exp (-(b ^ 2 / (32 * m))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := sum_perm_tail hm (fun i j => if h i j = z then (1 : ℝ) else 0) one_pos
    (fun i j => by split_ifs <;> norm_num) hb
  rw [one_pow, mul_one] at h1
  refine le_trans ?_ h1
  unfold prob
  refine mono _ fun σ => ?_
  have hle : (∑ i, ∑ j, if h i j = z then (1 : ℝ) else 0) / m ≤ 1 := by
    rw [div_le_one hm']
    calc _ ≤ ∑ _i : Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_boole]
          have : #(univ.filter fun j => h i j = z) ≤ 1 :=
            Finset.card_le_one.2 fun x hx y hy => hh i (by simp at hx hy; rw [hx, hy])
          exact_mod_cast this
      _ = m := by simp
  by_cases hc : 1 + b ≤ hits h σ z
  · rw [ite_eq_left hc, ite_eq_left]
    rw [hits_eq] at hc
    exact le_trans (by linarith) (le_abs_self _)
  · rw [ite_eq_right hc]; split_ifs <;> norm_num

/-- Two different indices collide with probability at most `1 / (m - 1)`. -/
theorem collide_le (h : Fin m → Fin m → G) (hh : ∀ i, Function.Injective (h i)) {i j : Fin m}
    (hij : i ≠ j) :
    ((m : ℝ) - 1) * mean (unif (Equiv.Perm (Fin m)))
      (fun σ => if h i (σ i) = h j (σ j) then (1 : ℝ) else 0) ≤ 1 := by
  have h1 : ∀ k ∈ univ.erase i, mean (unif (Equiv.Perm (Fin m)))
      (fun σ => if h i (σ i) = h j (σ j) then (1 : ℝ) else 0) =
      mean (unif (Equiv.Perm (Fin m))) (fun σ => if h i (σ i) = h j (σ k) then (1 : ℝ) else 0) := by
    intro k hk
    rw [← mean_unif_equiv (Equiv.mulRight (Equiv.swap j k))
      fun σ => if h i (σ i) = h j (σ k) then (1 : ℝ) else 0]
    have hki : k ≠ i := (Finset.mem_erase.1 hk).1
    simp [Equiv.swap_apply_of_ne_of_ne hij hki.symm]
  have h2 := Finset.sum_congr rfl h1
  rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (Fin.pos i), Nat.cast_one] at h2
  rw [h2, show (∑ x ∈ univ.erase i, mean (unif (Equiv.Perm (Fin m)))
      fun σ => if h i (σ i) = h j (σ x) then (1 : ℝ) else 0) = mean (unif (Equiv.Perm (Fin m)))
      fun σ => ∑ x ∈ univ.erase i, if h i (σ i) = h j (σ x) then (1 : ℝ) else 0 by
    simp only [mean, Finset.mul_sum]; rw [Finset.sum_comm]]
  refine (mono _ (g := fun _ => 1) fun σ => ?_).trans_eq (constant _ _)
  rw [Finset.sum_boole]
  have : #((univ.erase i).filter fun k => h i (σ i) = h j (σ k)) ≤ 1 :=
    Finset.card_le_one.2 fun x hx y hy => σ.injective (hh j (by
      rw [← (mem_filter.1 hx).2, (mem_filter.1 hy).2]))
  exact_mod_cast this

/-- The mean number of ordered pairs of indices with equal values is at most `2 m`. -/
theorem mean_sq_hits (hm : 1 < m) (h : Fin m → Fin m → G) (hh : ∀ i, Function.Injective (h i)) :
    mean (unif (Equiv.Perm (Fin m))) (fun σ => ∑ z, (hits h σ z : ℝ) ^ 2) ≤ 2 * m := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := by exact_mod_cast hm
    linarith
  have e : ∀ σ : Equiv.Perm (Fin m), ∑ z, (hits h σ z : ℝ) ^ 2 =
      ∑ i, ∑ j, if h i (σ i) = h j (σ j) then (1 : ℝ) else 0 := by
    intro σ
    simp only [hits_eq, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [eq_comm]
  simp only [e, mean_sum]
  calc _ ≤ ∑ i : Fin m, ∑ j : Fin m, ((if i = j then (1 : ℝ) else 0) + 1 / ((m : ℝ) - 1) *
        if i = j then 0 else 1) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [constant]
        · have := collide_le h hh hij
          simp only [hij, if_false, zero_add, mul_one]
          rw [le_div_iff₀ hm1]; linarith
    _ = 2 * m := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have : ∀ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else 1) = m - 1 := by
          intro i
          have h3 : ∀ j, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then 1 else 0 := by
            intro j; split_ifs <;> norm_num
          simp [h3, Finset.sum_sub_distrib]
        simp only [this]
        simp
        field_simp
        ring

/-- The total excess of the hit counts over `K`. -/
noncomputable def excess (h : Fin m → Fin m → G) (K : ℝ) (σ : Equiv.Perm (Fin m)) : ℝ :=
  ∑ z, max ((hits h σ z : ℝ) - K) 0

theorem swapLip_excess (h : Fin m → Fin m → G) (K : ℝ) : SwapLip (excess h K) 4 := by
  intro σ i j
  have h1 : |excess h K (σ * Equiv.swap i j) - excess h K σ| ≤
      ∑ z, |(hits h (σ * Equiv.swap i j) z : ℝ) - hits h σ z| := by
    unfold excess
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    congr 1; ring
  refine h1.trans ?_
  have hz : ∀ k ∈ (univ : Finset (Fin m)), k ∉ ({i, j} : Finset (Fin m)) → ∀ z,
      (if h k ((σ * Equiv.swap i j) k) = z then (1 : ℝ) else 0) -
        (if h k (σ k) = z then (1 : ℝ) else 0) = 0 := by
    intro k _ hk z
    simp only [mem_insert, mem_singleton, not_or] at hk
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
  calc _ ≤ ∑ z, ∑ k ∈ ({i, j} : Finset (Fin m)),
        ((if h k ((σ * Equiv.swap i j) k) = z then (1 : ℝ) else 0) +
          if h k (σ k) = z then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hits_eq, hits_eq, ← Finset.sum_sub_distrib,
          ← Finset.sum_subset (Finset.subset_univ {i, j}) fun k hk hk' => hz k hk hk' z]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        split_ifs <;> norm_num
    _ = ∑ k ∈ ({i, j} : Finset (Fin m)), (2 : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]; simp; norm_num
    _ ≤ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (#({i, j} : Finset (Fin m)) : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
        linarith

/-- Lemma 5.2(3): with high probability the total excess over `K` is at most `m / (2K) + b`. -/
theorem excess_tail (hm : 1 < m) (h : Fin m → Fin m → G) (hh : ∀ i, Function.Injective (h i))
    {K : ℝ} (hK : 0 < K) {b : ℝ} (hb : 0 ≤ b) :
    prob (unif (Equiv.Perm (Fin m))) (fun σ => m / (2 * K) + b ≤ excess h K σ) ≤
      2 * exp (-(b ^ 2 / (128 * m))) := by
  have h1 := perm_tail (by omega) (excess h K) (by norm_num) (swapLip_excess h K) hb
  have h2 : mean (unif (Equiv.Perm (Fin m))) (excess h K) ≤ m / (2 * K) := by
    have : ∀ σ, excess h K σ ≤ (4 * K)⁻¹ * ∑ z, (hits h σ z : ℝ) ^ 2 := by
      intro σ
      unfold excess
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => max_le ?_ (by positivity)
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((hits h σ z : ℝ) - 2 * K)]
    refine (mono _ this).trans ?_
    rw [RandomTree.Colour.mul]
    refine (mul_le_mul_of_nonneg_left (mean_sq_hits hm h hh) (by positivity)).trans_eq ?_
    field_simp; ring
  rw [show (8 * (m : ℝ) * 4 ^ 2) = 128 * m by ring] at h1
  refine le_trans ?_ h1
  unfold prob
  refine mono _ fun σ => ?_
  by_cases hc : m / (2 * K) + b ≤ excess h K σ
  · rw [ite_eq_left hc, ite_eq_left]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [ite_eq_right hc]; split_ifs <;> norm_num

/-- A set of values is hit at most `K |S| + excess` times. -/
theorem sum_hits_le (h : Fin m → Fin m → G) (K : ℝ) (σ : Equiv.Perm (Fin m)) (S : Finset G) :
    ∑ z ∈ S, (hits h σ z : ℝ) ≤ K * #S + excess h K σ := by
  calc _ ≤ ∑ z ∈ S, (K + max ((hits h σ z : ℝ) - K) 0) :=
        Finset.sum_le_sum fun z _ => by linarith [le_max_left ((hits h σ z : ℝ) - K) 0]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
        gcongr
        exact Finset.sum_le_univ_sum_of_nonneg fun z => le_max_right _ _

end CubeTiling
