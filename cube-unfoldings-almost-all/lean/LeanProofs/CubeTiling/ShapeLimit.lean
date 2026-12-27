import LeanProofs.CubeTiling.ShapeBound

/-!
# The limit of the expected number of automorphisms (Section 12)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real Filter Topology
open scoped Classical

variable {d : ℕ}

/-- The number of all trees on the facets. -/
def allT (d : ℕ) : ℝ := (2 * d : ℝ) ^ (2 * d - 2)

theorem allT_pos (hd : 1 ≤ d) : 0 < allT d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold allT; positivity

/-- Two-sided estimate for one symmetry. -/
theorem tr_two {V : Type} [Fintype V] {opp : V → V} {γ : Equiv.Perm V} (hopp : IsPairing opp) (hγ : γ ∈ syms opp)
    {m a : ℕ} (hm : 1 ≤ m) (hf : #(fxd γ) = 2 * m) (hr : #(reps γ) = a) (hN : Fintype.card V = 2 * m + 2 * a) :
    (2 * m : ℝ) ^ (2 * m - 2) * (1 - 1 / m) ^ m * (2 * m) ^ a ≤ tr opp γ ∧
    tr opp γ ≤ (2 * m : ℝ) ^ (2 * m - 2) * (1 - 1 / m) ^ m * (2 * m) ^ a +
      (2 * m : ℝ) ^ (2 * m - 2) * ((2 * m + 2 * a) ^ a - (2 * m) ^ a) := by
  obtain ⟨r, hr'⟩ := Finset.card_pos.1 (show 0 < #(fxd γ) by omega)
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : (#(legalTrees (oppD hγ)) : ℝ) = (2 * m : ℝ) ^ (2 * m - 2) * (1 - 1 / m) ^ m := by
    have h := legal_count (oppD_pairing hopp hγ) (by rw [Fintype.card_coe]; omega)
    rw [Fintype.card_coe, hf, show 2 * m / 2 = m by omega, show 2 * m - 1 = 2 * m - 2 + 1 by omega, pow_succ] at h
    push_cast at h
    have e : (2 : ℝ) / (2 * m) = 1 / m := by field_simp
    rw [e] at h
    have h2 : (2 * m : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ h2
    rw [h]; ring
  have h1 := legal_lower hopp hγ hr'
  have h2 := legal_upper hγ hr'
  rw [trees_fxd (by omega), hf, hr, hN] at h2
  rw [hf, hr] at h1
  constructor
  · rw [← hl]; unfold tr; exact_mod_cast h1
  · rw [← hl]
    have h3 : (tr opp γ) ≤ ((#(legalTrees (oppD hγ)) * (2 * m) ^ a +
      (2 * m) ^ (2 * m - 2) * ((2 * m + 2 * a) ^ a - (2 * m) ^ a) : ℕ) : ℝ) := by unfold tr; exact_mod_cast h2
    refine h3.trans (le_of_eq ?_)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left (by omega) a)]
    push_cast; ring

/-- The main factor in the contribution of a type with `a` moved pairs. -/
def mainF (a d : ℕ) : ℝ := (1 - a / d : ℝ) ^ (2 * d - a - 2) * (1 - 1 / ((d - a : ℕ) : ℝ)) ^ (d - a)

/-- The error factor. -/
def errF (a d : ℕ) : ℝ := (1 - a / d : ℝ) ^ (2 * d - 2 * a - 2) * (1 - (1 - a / d : ℝ) ^ a)

/-- The number of symmetries of the type, relative to `(2 d) ^ a`. -/
def cntF (i j d : ℕ) : ℝ := (d.descFactorial (2 * j + i) : ℝ) / d ^ (2 * j + i) * ((1 / 2) ^ (2 * j + i) *
  (1 / i.factorial * (1 / j.factorial)))

theorem con_two {i j : ℕ} (h : 2 * j + i < d) :
    cntF i j d * mainF (2 * j + i) d ≤ con d i j / allT d ∧
    con d i j / allT d ≤ cntF i j d * (mainF (2 * j + i) d + errF (2 * j + i) d) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * j + i := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, d = m + a := ⟨d - a, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm1
  have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hT := allT_pos (d := d) (by omega)
  have hz : ∀ z ∈ dcls d i j, _ := fun z hz => tr_two (opp := facetOpp (d := d)) (γ := sg z) (m := m) (a := a)
    facetOpp_pairing (sg_mem z) hm1 (by
      have := fxd_card (γ := sg z)
      rw [moved_sg, dcls_coord hz, card_facet] at this; omega) (by
      obtain ⟨a1, a2, -⟩ := mem_dcls.1 hz
      have := inv_card (sg_invol.2 ⟨(mem_invs.1 a1).1, a2⟩)
      rw [moved_sg, dcls_coord hz] at this; omega) (by rw [card_facet]; omega)
  have hc : (#(dcls d i j) : ℝ) = cntF i j d * (2 * d) ^ a := by
    have h1 : (#(dcls d i j) : ℝ) * (i.factorial * j.factorial) = d.descFactorial a := by
      rw [ha]; exact_mod_cast dcls_card h.le
    have hi : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
    have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    unfold cntF
    rw [← ha, ← h1, mul_pow, one_div_pow]
    field_simp
  have hρ : (1 - a / d : ℝ) = 2 * m / (2 * d) := by
    have : (d : ℝ) = m + a := by exact_mod_cast hm
    rw [mul_div_mul_left _ _ (by norm_num), eq_div_iff hdp.ne', sub_mul, div_mul_cancel₀ _ hdp.ne']; linarith
  have hdm : (2 * m + 2 * a : ℝ) = 2 * d := by
    have : (d : ℝ) = m + a := by exact_mod_cast hm
    linarith
  have e1 : (2 * d : ℝ) ^ a * ((2 * m : ℝ) ^ (2 * m - 2) * (1 - 1 / m) ^ m * (2 * m) ^ a) = allT d * mainF a d := by
    unfold mainF allT
    rw [hρ, show d - a = m by omega, div_pow, show 2 * d - a - 2 = (2 * m - 2) + a by omega,
      show 2 * d - 2 = (2 * m - 2) + a + a by omega, pow_add _ (2 * m - 2 + a) a, pow_add (2 * m : ℝ)]
    have : (2 * d : ℝ) ^ (2 * m - 2 + a) ≠ 0 := by positivity
    field_simp
  have e2 : (2 * d : ℝ) ^ a * ((2 * m : ℝ) ^ (2 * m - 2) * ((2 * m + 2 * a) ^ a - (2 * m) ^ a)) = allT d * errF a d := by
    unfold errF allT
    rw [hρ, hdm, div_pow, div_pow, show 2 * d - 2 * a - 2 = 2 * m - 2 by omega,
      show 2 * d - 2 = (2 * m - 2) + a + a by omega, pow_add _ (2 * m - 2 + a) a, pow_add (2 * d : ℝ)]
    have h1 : (2 * d : ℝ) ^ (2 * m - 2) ≠ 0 := by positivity
    have h2 : (2 * d : ℝ) ^ a ≠ 0 := by positivity
    field_simp
  have hcn : 0 ≤ cntF i j d := by unfold cntF; positivity
  rw [← ha, le_div_iff₀ hT, div_le_iff₀ hT]
  constructor
  · calc _ = cntF i j d * (allT d * mainF a d) := by ring
      _ = #(dcls d i j) * ((2 * m : ℝ) ^ (2 * m - 2) * (1 - 1 / m) ^ m * (2 * m) ^ a) := by rw [← e1, hc]; ring
      _ ≤ _ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun z h => (hz z h).1
  · calc _ ≤ #(dcls d i j) * ((2 * m : ℝ) ^ (2 * m - 2) * (1 - 1 / m) ^ m * (2 * m) ^ a +
          (2 * m : ℝ) ^ (2 * m - 2) * ((2 * m + 2 * a) ^ a - (2 * m) ^ a)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun z h => (hz z h).2
      _ = cntF i j d * (allT d * mainF a d + allT d * errF a d) := by rw [← e1, ← e2, hc]; ring
      _ = _ := by ring

theorem lim_rho (a : ℕ) : Tendsto (fun d : ℕ => (1 - a / d : ℝ)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ))

theorem lim_pow (a : ℕ) : Tendsto (fun d : ℕ => (1 - a / d : ℝ) ^ d) atTop (𝓝 (exp (-a))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-(a : ℝ))).congr fun d => ?_
  rw [neg_div, ← sub_eq_add_neg]

theorem lim_pow2 (a c : ℕ) : Tendsto (fun d : ℕ => (1 - a / d : ℝ) ^ (2 * d - c)) atTop (𝓝 (exp (-2) ^ a)) := by
  have h := ((lim_pow a).pow 2).div ((lim_rho a).pow c) (by norm_num)
  have e : exp (-a) ^ 2 / 1 ^ c = exp (-2) ^ a := by
    rw [one_pow, div_one, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (a + c)] with d hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hx : (1 - a / d : ℝ) ≠ 0 := by
    have : (a : ℝ) / d < 1 := by rw [div_lt_one hdp]; exact_mod_cast (show a < d by omega)
    linarith
  show ((1 - a / d : ℝ) ^ d) ^ 2 / (1 - a / d : ℝ) ^ c = _
  rw [div_eq_iff (pow_ne_zero _ hx), ← pow_mul, ← pow_add]; congr 1; omega

theorem lim_main (a : ℕ) : Tendsto (mainF a) atTop (𝓝 (exp (-2) ^ a * exp (-1))) := by
  unfold mainF
  refine Tendsto.mul ?_ ?_
  · refine (lim_pow2 a (a + 2)).congr fun d => ?_
    rw [Nat.sub_sub]
  · have := (lim_pow 1).comp (tendsto_sub_atTop_nat a)
    simpa [Function.comp_def] using this

theorem lim_err (a : ℕ) : Tendsto (errF a) atTop (𝓝 0) := by
  unfold errF
  have h1 := lim_pow2 a (2 * a + 2)
  have h2 : Tendsto (fun d : ℕ => 1 - (1 - a / d : ℝ) ^ a) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((lim_rho a).pow a)
  have := h1.mul h2
  rw [mul_zero] at this
  refine this.congr fun d => ?_
  rw [Nat.sub_sub]

theorem lim_cnt (i j : ℕ) : Tendsto (cntF i j) atTop (𝓝 ((1 / 2) ^ (2 * j + i) * (1 / i.factorial * (1 / j.factorial)))) := by
  unfold cntF
  have h : Tendsto (fun d : ℕ => (d.descFactorial (2 * j + i) : ℝ) / d ^ (2 * j + i)) atTop (𝓝 1) := by
    obtain ⟨a, ha⟩ : ∃ a, a = 2 * j + i := ⟨_, rfl⟩
    rw [← ha]
    have h1 := (lim_rho a).pow a
    rw [one_pow] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop a] with d hd
      have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      rw [le_div_iff₀ (by positivity), ← mul_pow, sub_mul, div_mul_cancel₀ _ hdp.ne', one_mul]
      have h2 : (d - a) ^ a ≤ d.descFactorial a :=
        (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_sub_le_descFactorial d a)
      rw [← Nat.cast_sub hd.le]; exact_mod_cast h2
    · filter_upwards [eventually_gt_atTop 0] with d hd
      have hdp : (0 : ℝ) < d := by exact_mod_cast hd
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.descFactorial_le_pow _ _
  simpa using h.mul_const _

theorem lim_con (i j : ℕ) : Tendsto (fun d => con d i j / allT d) atTop
    (𝓝 ((1 / 2) ^ (2 * j + i) * (1 / i.factorial * (1 / j.factorial)) * (exp (-2) ^ (2 * j + i) * exp (-1)))) := by
  have h1 := (lim_cnt i j).mul (lim_main (2 * j + i))
  have h2 := (lim_cnt i j).mul ((lim_main (2 * j + i)).add (lim_err (2 * j + i)))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 * j + i)] with d hd using (con_two hd).1
  · filter_upwards [eventually_gt_atTop (2 * j + i)] with d hd using (con_two hd).2

/-- The longer cycles vanish in the limit. -/
theorem lim_long : Tendsto (fun d => (∑ γ ∈ (syms (facetOpp (d := d))).filter (fun γ => ¬ ∀ v, γ (γ v) = v),
    tr facetOpp γ) / allT d) atTop (𝓝 0) := by
  let t : ℕ → ℝ := fun d => ((2 * d : ℝ)⁻¹) ^ ((6 : ℕ) : ℝ)⁻¹
  have ht : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => ((2 * d : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have := h1.rpow_const (p := ((6 : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at this
  have h2 : Tendsto (fun d => 19 * 9 * (4 * t d ^ 2)) atTop (𝓝 0) := by
    simpa using ((ht.pow 2).const_mul 4).const_mul (19 * 9)
  have h3 : ∀ᶠ d in atTop, t d ^ 2 ≤ 1 / 4 := by
    have := ht.pow 2
    rw [zero_pow (by norm_num)] at this
    exact this.eventually (eventually_le_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    exact div_nonneg (Finset.sum_nonneg fun _ _ => tr_nonneg) (allT_pos hd).le
  · filter_upwards [eventually_ge_atTop 1, h3] with d hd h
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_iff₀ (allT_pos hd), mul_comm]
    refine long_small hd (by positivity) h ?_
    show (((2 * d : ℝ)⁻¹) ^ ((6 : ℕ) : ℝ)⁻¹) ^ 6 * _ = 1
    rw [Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]; field_simp

theorem con_zero {i j : ℕ} (h : d < 2 * j + i) : con d i j = 0 := by unfold con; rw [dcls_empty h]; rfl

theorem con_nonneg {i j : ℕ} : 0 ≤ con d i j := Finset.sum_nonneg fun _ _ => tr_nonneg

theorem summ_fact : Summable fun p : ℕ × ℕ => 19 * ((1 : ℝ) / p.1.factorial * (1 / p.2.factorial)) := by
  have h : Summable fun n : ℕ => (1 : ℝ) / n.factorial := by
    simpa using NormedSpace.expSeries_div_summable (𝔸 := ℝ) (1 : ℝ)
  exact (h.mul_of_nonneg h (fun _ => by positivity) fun _ => by positivity).mul_left 19

/-- The sum over all symmetries. -/
def allS (d : ℕ) : ℝ := ∑ γ ∈ syms (facetOpp (d := d)), tr facetOpp γ

theorem allS_eq (d : ℕ) : allS d = ∑ p ∈ range (d + 1) ×ˢ range (d + 1), con d p.1 p.2 +
    ∑ γ ∈ (syms (facetOpp (d := d))).filter (fun γ => ¬ ∀ v, γ (γ v) = v), tr facetOpp γ := by
  have := sum_symInv (d := d) fun γ => tr facetOpp γ
  unfold con
  rw [← this]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem lim_all : Tendsto (fun d => allS d / allT d) atTop (𝓝 (exp (-1 + exp (-2) / 2 + exp (-4) / 4))) := by
  have h1 : Tendsto (fun d => ∑' p : ℕ × ℕ, con d p.1 p.2 / allT d) atTop
      (𝓝 (∑' p : ℕ × ℕ, (1 / 2) ^ (2 * p.2 + p.1) * (1 / p.1.factorial * (1 / p.2.factorial)) *
        (exp (-2) ^ (2 * p.2 + p.1) * exp (-1)))) := by
    refine tendsto_tsum_of_dominated_convergence summ_fact (fun p => lim_con p.1 p.2) ?_
    filter_upwards [eventually_ge_atTop 1] with d hd p
    rw [Real.norm_of_nonneg (div_nonneg con_nonneg (allT_pos hd).le), div_le_iff₀ (allT_pos hd), mul_comm]
    exact con_le hd p.1 p.2
  have h2 : ∑' p : ℕ × ℕ, ((1 / 2 : ℝ) ^ (2 * p.2 + p.1) * (1 / p.1.factorial * (1 / p.2.factorial)) *
        (exp (-2) ^ (2 * p.2 + p.1) * exp (-1))) = exp (-1 + exp (-2) / 2 + exp (-4) / 4) := by
    obtain ⟨y, hy⟩ : ∃ y, y = exp (-2) / 2 := ⟨_, rfl⟩
    have hy2 : y ^ 2 = exp (-4) / 4 := by
      rw [hy, div_pow, ← Real.exp_nat_mul]; norm_num
    have hexp : ∀ x : ℝ, ∑' n : ℕ, x ^ n / n.factorial = exp x := fun x => by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hs : ∀ x : ℝ, Summable fun n : ℕ => ‖x ^ n / n.factorial‖ := fun x =>
      (NormedSpace.expSeries_div_summable (𝔸 := ℝ) x).norm
    calc _ = ∑' p : ℕ × ℕ, exp (-1) * (y ^ p.1 / p.1.factorial * ((y ^ 2) ^ p.2 / p.2.factorial)) := by
          refine tsum_congr fun p => ?_
          rw [hy, ← pow_mul, div_pow, div_pow, div_pow, one_pow, pow_add, pow_add]; field_simp
      _ = exp (-1) * (exp y * exp (y ^ 2)) := by
          rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm (hs y) (hs (y ^ 2)), hexp, hexp]
      _ = _ := by rw [hy2, hy, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h2] at h1
  have h3 := h1.add lim_long
  rw [add_zero] at h3
  refine h3.congr fun d => ?_
  rw [allS_eq, add_div]
  congr 1
  rw [Finset.sum_div]
  refine tsum_eq_sum fun p hp => ?_
  rw [con_zero, zero_div]
  by_contra h
  exact hp (mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩)

/-- Automorphisms that move many points contribute little. -/
theorem tail_small {ε : ℝ} (hε : 0 < ε) : ∃ h d0 : ℕ, ∀ d ≥ d0,
    ∑ γ ∈ (syms (facetOpp (d := d))).filter (fun γ => h ≤ #(moved γ)), tr facetOpp γ ≤ ε * allT d := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 summ_fact (ε / 2) (by positivity)
  obtain ⟨h, hh⟩ : ∃ h : ℕ, ∀ p ∈ s, 2 * (2 * p.2 + p.1) < h :=
    ⟨s.sup (fun p => 2 * (2 * p.2 + p.1)) + 1, fun p hp =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ => 2 * (2 * p.2 + p.1)) hp)⟩
  obtain ⟨d0, h0⟩ := eventually_atTop.1 ((lim_long.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 2 by positivity))).and
    (eventually_ge_atTop 1))
  refine ⟨h, d0, fun d hd => ?_⟩
  obtain ⟨h1, h2⟩ := h0 d hd
  have hT := allT_pos h2
  rw [div_le_iff₀ hT] at h1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun γ : Equiv.Perm (Facet d) => ∀ v, γ (γ v) = v)]
  have a1 : ∑ γ ∈ ((syms (facetOpp (d := d))).filter fun γ => h ≤ #(moved γ)).filter (fun γ => ¬ ∀ v, γ (γ v) = v),
      tr facetOpp γ ≤ ε / 2 * allT d := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => tr_nonneg) h1
    exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have a2 : ∑ γ ∈ ((syms (facetOpp (d := d))).filter fun γ => h ≤ #(moved γ)).filter (fun γ => ∀ v, γ (γ v) = v),
      tr facetOpp γ ≤ ε / 2 * allT d := by
    have e1 : ∑ γ ∈ ((syms (facetOpp (d := d))).filter fun γ => h ≤ #(moved γ)).filter (fun γ => ∀ v, γ (γ v) = v),
        tr facetOpp γ = ∑ γ ∈ symInv (facetOpp (d := d)), if h ≤ #(moved γ) then tr facetOpp γ else 0 := by
      rw [Finset.filter_comm, Finset.sum_filter]; rfl
    rw [e1, sum_symInv]
    let R := range (d + 1) ×ˢ range (d + 1)
    have e2 : ∀ p ∈ R, (∑ z ∈ dcls d p.1 p.2, if h ≤ #(moved (sg z)) then tr (facetOpp (d := d)) (sg z) else 0) ≤
        if p ∈ s then 0 else allT d * (19 * ((1 : ℝ) / p.1.factorial * (1 / p.2.factorial))) := by
      intro p _
      split_ifs with hp
      · refine (Finset.sum_eq_zero fun z hz => ?_).le
        rw [if_neg]; rw [moved_sg, dcls_coord hz]; exact not_le.2 (hh p hp)
      · refine le_trans (Finset.sum_le_sum fun z _ => ?_) (con_le h2 p.1 p.2)
        split_ifs
        · exact le_rfl
        · exact tr_nonneg
    refine (Finset.sum_le_sum e2).trans ?_
    have e3 : (∑ p ∈ R, if p ∈ s then 0 else allT d * (19 * ((1 : ℝ) / p.1.factorial * (1 / p.2.factorial)))) =
        allT d * ∑ p ∈ R \ s, 19 * ((1 : ℝ) / p.1.factorial * (1 / p.2.factorial)) := by
      rw [Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ s <;> simp [hp]
    rw [e3, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hT.le
    exact (le_abs_self _).trans (hs _ Finset.sdiff_disjoint).le
  linarith

end CubeTiling
