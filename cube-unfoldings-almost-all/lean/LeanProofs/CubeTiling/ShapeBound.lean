import LeanProofs.CubeTiling.SymSplit

/-!
# The expected number of automorphisms is bounded (Lemma 12.1)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

/-- The number of legal trees that `γ` preserves. -/
def tr {V : Type} [Fintype V] (opp : V → V) (γ : Equiv.Perm V) : ℝ :=
  #((legalTrees opp).filter fun T => act γ T = T)

theorem tr_nonneg {V : Type} [Fintype V] {opp : V → V} {γ : Equiv.Perm V} : 0 ≤ tr opp γ := Nat.cast_nonneg _

section Tree
variable {V : Type} [Fintype V] {opp : V → V} {γ : Equiv.Perm V}

theorem fxd_even (hopp : IsPairing opp) (hγ : γ ∈ syms opp) : ∃ m, #(fxd γ) = 2 * m := by
  obtain ⟨m, hm⟩ := pairing_even (oppD_pairing hopp hγ)
  exact ⟨m, by rwa [Fintype.card_coe] at hm⟩

theorem trees_card (h : 2 ≤ Fintype.card V) : #(trees V) = Fintype.card V ^ (Fintype.card V - 2) := by
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h1 := card_trees (V := V)
  rw [show Fintype.card V - 1 = Fintype.card V - 2 + 1 by omega, pow_succ] at h1
  exact Nat.eq_of_mul_eq_mul_right (by omega) h1

theorem trees_fxd (h : 2 ≤ #(fxd γ)) : #(trees (fxd γ)) = #(fxd γ) ^ (#(fxd γ) - 2) := by
  have := trees_card (V := fxd γ) (by rwa [Fintype.card_coe])
  rwa [Fintype.card_coe] at this

theorem legal_sub : #((legalTrees opp).filter fun T => act γ T = T) ≤ #((trees V).filter fun T => act γ T = T) := by
  refine Finset.card_le_card fun T hT => ?_
  rw [mem_filter, mem_legal] at hT
  rw [mem_filter, mem_trees]
  exact ⟨hT.1.tree, hT.2⟩

theorem tree_bound (hopp : IsPairing opp) (hγ : γ ∈ syms opp) (hN : 2 ≤ Fintype.card V) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) (ht : t ^ 6 * Fintype.card V = 1) :
    tr opp γ ≤ (Fintype.card V : ℝ) ^ (Fintype.card V - 2) *
      ((1 + if #(moved γ) = Fintype.card V then (Fintype.card V : ℝ) ^ 2 else 0) *
        (t ^ (3 * #(mv2 γ)) * t ^ (4 * #(mv3 γ)))) := by
  have hr := reps_card (γ := γ)
  have hm := moved_card (γ := γ)
  have hf := fxd_card (γ := γ)
  have hNp : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hconv : ∀ a b : ℕ, (Fintype.card V : ℝ) ^ a = (Fintype.card V : ℝ) ^ (a + b) * t ^ (6 * b) := fun a b => by
    rw [pow_add, pow_mul, mul_assoc, ← mul_pow, mul_comm (Fintype.card V : ℝ), ht, one_pow, mul_one]
  rw [← pow_add]
  obtain ⟨m, hfm⟩ := fxd_even hopp hγ
  by_cases hz : #(fxd γ) = 0
  · rw [if_pos (by omega)]
    have hfree : ∀ v, γ v ≠ v := fun v hv =>
      Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hz) v (mem_fxd.2 hv)
    have h2 : tr opp γ ≤ (Fintype.card V : ℝ) ^ #(reps γ) := by
      have := (legal_sub (opp := opp)).trans (fixed_free hfree)
      unfold tr; exact_mod_cast this
    refine h2.trans ?_
    rw [hconv #(reps γ) (Fintype.card V - #(reps γ)), show #(reps γ) + (Fintype.card V - #(reps γ)) =
      Fintype.card V - 2 + 2 by omega, pow_add, mul_assoc]
    gcongr ?_ * ?_
    gcongr ?_ * ?_
    · linarith
    · exact pow_le_pow_of_le_one h0.le h1 (by omega)
  · rw [if_neg (by omega), add_zero, one_mul]
    obtain ⟨r, hr'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hz)
    have h2 : tr opp γ ≤ ((#(fxd γ) : ℕ) : ℝ) ^ (#(fxd γ) - 2) * (Fintype.card V : ℝ) ^ #(reps γ) := by
      have := (legal_sub (opp := opp)).trans (fixed_upper (γ := γ) hr')
      rw [trees_fxd (by omega)] at this
      unfold tr; exact_mod_cast this
    have h3 : ((#(fxd γ) : ℕ) : ℝ) ^ (#(fxd γ) - 2) ≤ (Fintype.card V : ℝ) ^ (#(fxd γ) - 2) := by
      gcongr; omega
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_)
    rw [← pow_add, hconv (#(fxd γ) - 2 + #(reps γ)) (#(moved γ) - #(reps γ)), show #(fxd γ) - 2 + #(reps γ) +
      (#(moved γ) - #(reps γ)) = Fintype.card V - 2 by omega]
    gcongr ?_ * ?_
    exact pow_le_pow_of_le_one h0.le h1 (by omega)

end Tree

/-! ### Summing over the symmetries -/

variable {d : ℕ}

theorem sq_le_two_pow (d : ℕ) : 2 * d ^ 2 ≤ 9 * 2 ^ d := by
  rcases Nat.lt_or_ge d 4 with h | h
  · interval_cases d <;> norm_num
  · induction d, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith

theorem moved_even {γ : Equiv.Perm (Facet d)} (hγ : γ ∈ syms (facetOpp (d := d))) :
    ∃ a, a ≤ d ∧ #(moved γ) = 2 * a := by
  obtain ⟨z, rfl⟩ := exists_sg hγ
  refine ⟨_, ?_, moved_sg z⟩
  have := Finset.card_le_univ (mcoord z); rwa [Fintype.card_fin] at this

theorem corr {γ : Equiv.Perm (Facet d)} (hγ : γ ∈ syms (facetOpp (d := d))) :
    (1 + if #(moved γ) = Fintype.card (Facet d) then (Fintype.card (Facet d) : ℝ) ^ 2 else 0) ≤
      19 * √2 ^ #(moved γ) := by
  obtain ⟨a, ha, h⟩ := moved_even hγ
  rw [card_facet, h, pow_mul, Real.sq_sqrt (by norm_num)]
  have h1 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  split_ifs with e
  · have : a = d := by omega
    subst this
    have h2 : (2 * a ^ 2 : ℝ) ≤ 9 * 2 ^ a := by exact_mod_cast sq_le_two_pow a
    push_cast; nlinarith
  · linarith

/-- The weight of the types of involutions. -/
theorem dcls_le (i j : ℕ) (hd : 1 ≤ d) :
    (#(dcls d i j) : ℝ) * ((1 : ℝ) / d) ^ (2 * j + i) ≤ 1 / i.factorial * (1 / j.factorial) := by
  have hi : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases Nat.lt_or_ge d (2 * j + i) with h | h
  · rw [dcls_empty h]; simp; positivity
  · have h1 : (#(dcls d i j) : ℝ) * (i.factorial * j.factorial) ≤ (d : ℝ) ^ (2 * j + i) := by
      exact_mod_cast (dcls_card h).le.trans (Nat.descFactorial_le_pow _ _)
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity), one_div_mul_one_div, one_div_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact h1

theorem inv_fact_sum (s t : Finset ℕ) :
    ∑ p ∈ s ×ˢ t, (1 : ℝ) / p.1.factorial * (1 / p.2.factorial) ≤ 9 := by
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have h : ∀ s : Finset ℕ, ∑ i ∈ s, (1 : ℝ) / i.factorial ≤ 3 := fun s => by
    have h1 : ∑ i ∈ s, (1 : ℝ) / i.factorial ≤ exp 1 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      refine le_trans (le_of_eq ?_) ((NormedSpace.expSeries_div_summable (𝔸 := ℝ) 1).sum_le_tsum s fun i _ => by positivity)
      simp
    linarith [Real.exp_one_lt_d9]
  calc _ ≤ (3 : ℝ) * 3 := by
        gcongr
        · exact h s
        · exact h t
    _ = 9 := by norm_num

theorem inv_sum (hd : 1 ≤ d) : ∑ τ ∈ symInv (facetOpp (d := d)), √(1 / d) ^ #(moved τ) ≤ 9 := by
  rw [sum_symInv]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (inv_fact_sum (range (d + 1)) (range (d + 1)))
  refine le_trans (le_of_eq ?_) (dcls_le p.1 p.2 hd)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [moved_sg, dcls_coord hz, pow_mul, Real.sq_sqrt (by positivity)]

theorem long_sum {x : ℝ} (hx : 0 ≤ x) (h : 2 * (2 * d * x) ≤ 1) :
    ∑ ρ ∈ (syms (facetOpp (d := d))).filter (fun ρ => #(moved ρ) ≠ 0), √x ^ #(moved ρ) ≤ 4 * d * x := by
  have h0 : 0 ≤ 2 * d * x := by positivity
  rw [← Finset.sum_fiberwise_of_maps_to (t := (range d).image Nat.succ) (g := fun ρ => #(moved ρ) / 2)]
  · rw [Finset.sum_image fun a _ b _ e => Nat.succ_injective e]
    have h1 : ∀ b ∈ range d, ∑ ρ ∈ ((syms (facetOpp (d := d))).filter fun ρ => #(moved ρ) ≠ 0).filter
        (fun ρ => #(moved ρ) / 2 = b.succ), √x ^ #(moved ρ) ≤ (2 * d * x) * (1 / 2) ^ b := by
      intro b _
      have h2 : ∀ ρ ∈ ((syms (facetOpp (d := d))).filter fun ρ => #(moved ρ) ≠ 0).filter
          (fun ρ => #(moved ρ) / 2 = b.succ), ρ ∈ syms (facetOpp (d := d)) ∧ #(moved ρ) = 2 * b.succ := by
        intro ρ hρ
        obtain ⟨a, e⟩ := mem_filter.1 hρ
        obtain ⟨c, -, hc⟩ := moved_even (mem_filter.1 a).1
        exact ⟨(mem_filter.1 a).1, by omega⟩
      rw [Finset.sum_congr rfl fun ρ hρ => by rw [(h2 ρ hρ).2], Finset.sum_const, nsmul_eq_mul, pow_mul, Real.sq_sqrt hx]
      have h3 : #(((syms (facetOpp (d := d))).filter fun ρ => #(moved ρ) ≠ 0).filter
          (fun ρ => #(moved ρ) / 2 = b.succ)) ≤ (2 * d) ^ b.succ :=
        (Finset.card_le_card fun ρ hρ => mem_filter.2 (h2 ρ hρ)).trans (count_moved _)
      calc _ ≤ (((2 * d) ^ b.succ : ℕ) : ℝ) * x ^ b.succ := by gcongr
        _ = (2 * d * x) * (2 * d * x) ^ b := by push_cast; rw [← mul_pow, pow_succ']
        _ ≤ _ := by gcongr; linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h4 : ∑ b ∈ range d, (1 / 2 : ℝ) ^ b ≤ 2 := by
      have := (summable_geometric_two).sum_le_tsum (range d) fun i _ => by positivity
      rwa [tsum_geometric_two] at this
    nlinarith
  · intro ρ hρ
    obtain ⟨a, h⟩ := mem_filter.1 (mem_coe.1 hρ)
    obtain ⟨c, h1, h2⟩ := moved_even a
    exact mem_coe.2 (mem_image.2 ⟨c - 1, mem_range.2 (by omega), by omega⟩)

/-- Symmetries with a longer cycle contribute little. -/
theorem long_small (hd : 1 ≤ d) {t : ℝ} (h0 : 0 < t) (h1 : t ^ 2 ≤ 1 / 4) (ht : t ^ 6 * (2 * d) = 1) :
    ∑ γ ∈ (syms (facetOpp (d := d))).filter (fun γ => ¬ ∀ v, γ (γ v) = v), tr facetOpp γ ≤
      (2 * d : ℝ) ^ (2 * d - 2) * (19 * 9 * (4 * t ^ 2)) := by
  have hN : Fintype.card (Facet d) = 2 * d := card_facet d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht1 : t ≤ 1 := by nlinarith
  have e1 : √(1 / d) = √2 * t ^ 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_eq_iff hd'.ne']
    symm
    calc _ = (√2 * √2) * t ^ 6 * d := by ring
      _ = 1 := by rw [this]; linarith
  have e2 : √(2 * t ^ 8) = √2 * t ^ 4 := by
    rw [Real.sqrt_mul (by norm_num), show t ^ 8 = (t ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hx : 2 * d * (2 * t ^ 8) = 2 * t ^ 2 := by
    calc _ = 2 * t ^ 2 * (t ^ 6 * (2 * d)) := by ring
      _ = _ := by rw [ht, mul_one]
  have hs := split_sum (opp := facetOpp (d := d)) facetOpp_pairing (fun n => √(1 / d) ^ n) (fun n => √(2 * t ^ 8) ^ n)
    (fun _ => by positivity) fun _ => by positivity
  have hb : ∀ γ ∈ (syms (facetOpp (d := d))).filter (fun γ => ¬ ∀ v, γ (γ v) = v), tr facetOpp γ ≤
      (2 * d : ℝ) ^ (2 * d - 2) * (19 * (√(1 / d) ^ #(mv2 γ) * √(2 * t ^ 8) ^ #(mv3 γ))) := by
    intro γ hγ
    have h2 := (mem_filter.1 hγ).1
    have h3 := tree_bound (opp := facetOpp (d := d)) facetOpp_pairing h2 (by omega) h0 ht1 (by rw [hN]; push_cast; exact ht)
    have h4 := corr h2
    refine h3.trans ?_
    rw [hN] at h4 ⊢
    push_cast at h4 ⊢
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)) (by positivity)
    rw [e1, e2, ← moved_card, mul_pow, mul_pow, pow_add, pow_mul, pow_mul]; ring
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_assoc 19]
  refine mul_le_mul_of_nonneg_left (hs.trans ?_) (by norm_num)
  have h5 := long_sum (d := d) (x := 2 * t ^ 8) (by positivity) (by rw [hx]; linarith)
  refine mul_le_mul (inv_sum hd) (h5.trans (le_of_eq ?_)) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  linarith

/-- The contribution of one type of involution. -/
def con (d i j : ℕ) : ℝ := ∑ z ∈ dcls d i j, tr (facetOpp (d := d)) (sg z)

theorem con_le (hd : 1 ≤ d) (i j : ℕ) :
    con d i j ≤ (2 * d : ℝ) ^ (2 * d - 2) * (19 * (1 / i.factorial * (1 / j.factorial))) := by
  have hN : Fintype.card (Facet d) = 2 * d := card_facet d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨t, h0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 6 * (2 * d) = 1 := by
    refine ⟨((2 * d : ℝ)⁻¹) ^ ((6 : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
    rw [Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]; field_simp
  have ht1 : t ≤ 1 := by
    by_contra h
    have : 1 ≤ t ^ 6 := one_le_pow₀ (by linarith)
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hb : ∀ z ∈ dcls d i j, tr (facetOpp (d := d)) (sg z) ≤
      (2 * d : ℝ) ^ (2 * d - 2) * (19 * ((1 : ℝ) / d) ^ (2 * j + i)) := by
    intro z hz
    obtain ⟨a1, a2, -⟩ := mem_dcls.1 hz
    have hinv := sg_invol.2 ⟨(mem_invs.1 a1).1, a2⟩
    have h3 := tree_bound (opp := facetOpp (d := d)) facetOpp_pairing (sg_mem z) (by omega) h0 ht1 (by rw [hN]; push_cast; exact ht)
    have h4 := corr (sg_mem z)
    have h5 : #(mv3 (sg z)) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv; exact (mem_filter.1 hv).2 (hinv v)
    have h6 : #(mv2 (sg z)) = 2 * (2 * j + i) := by
      have := moved_card (γ := sg z)
      rw [h5, moved_sg, dcls_coord hz] at this; omega
    refine h3.trans ?_
    rw [hN] at h4 ⊢
    push_cast at h4 ⊢
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)) (by positivity)
    rw [h5, h6, moved_sg, dcls_coord hz, pow_mul √2, Real.sq_sqrt (by norm_num), mul_zero, pow_zero, mul_one,
      show 3 * (2 * (2 * j + i)) = 6 * (2 * j + i) by ring, pow_mul t, mul_assoc, ← mul_pow]
    congr 2
    rw [eq_div_iff hd'.ne']; linarith
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have := dcls_le i j hd
  have hp : (0 : ℝ) ≤ (2 * d : ℝ) ^ (2 * d - 2) := by positivity
  calc _ = (2 * d : ℝ) ^ (2 * d - 2) * (19 * (#(dcls d i j) * ((1 : ℝ) / d) ^ (2 * j + i))) := by ring
    _ ≤ _ := by gcongr

end CubeTiling
