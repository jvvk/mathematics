import LeanProofs.CubeTiling.Extension
import LeanProofs.CubeTiling.Hidden
import LeanProofs.CubeTiling.Fourier

/-!
# The extension theorem (Theorem 5.1)

A uniform random bijection has the properties required by `extension` with high probability
(Lemma 5.2), so the outside labelling extends to all cells.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset Real RandomTree RandomTree.Colour

variable {M m : ℕ} [NeZero M]

theorem lin_exp_small {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → 4 * (M : ℝ) * (2 * exp (-(γ * M))) ≤ δ := by
  have a := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hs : Filter.Tendsto (fun x : ℝ => γ * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hγ
  have c := ((a.comp hs).const_mul (8 / γ)).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at c
  obtain ⟨M0, h⟩ := Filter.eventually_atTop.1 (c.eventually (gt_mem_nhds hδ))
  refine ⟨M0, fun M hM => (le_of_eq ?_).trans (h M hM).le⟩
  simp only [Function.comp, pow_one]
  field_simp; ring

/-- Lemma 5.2(2): the average of a regular set over the shifted sums. -/
theorem avg_tail {R : ZMod M → ℝ} {r ω : ℝ} (hω : 0 ≤ ω) (hreg : Reg R r ω) (hm : 0 < m)
    (hmM : (m : ℝ) ≤ M) (a b : Fin m → ZMod M) (ha : Function.Injective a)
    (hb : Function.Injective b) (z : ZMod M) {t : ℝ} (ht : 0 ≤ t) :
    prob (unif (Equiv.Perm (Fin m)))
      (fun σ => 2 * ω * M + t < |∑ i, R (a i + b (σ i) - z) - m * r|) ≤
      2 * exp (-(t ^ 2 / (32 * m))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h01 : ∀ w, 0 ≤ R w ∧ R w ≤ 1 := fun w => by
    rcases hreg.zero_one w with h | h <;> rw [h] <;> norm_num
  have h1 := sum_perm_tail hm (fun i j => R (a i + b j - z)) one_pos (fun i j => h01 _) ht
  rw [one_pow, mul_one] at h1
  refine le_trans ?_ h1
  have hshift : ∑ w, R (w - z) = ∑ w, R w := Equiv.sum_comp (Equiv.subRight z) R
  have h2 := bilinear_bound (fun w => R (w - z) - avg R) (W := ω * M) (by positivity)
    (by
      rw [Finset.sum_sub_distrib, hshift]
      simp [avg, ZMod.card]; field_simp; simp)
    (fun χ hχ => by
      have e : ∑ w, ((R (w - z) - avg R : ℝ) : ℂ) * χ w = χ z * ∑ w, (R w : ℂ) * χ w := by
        have h0 : ∑ w, χ w = 0 := AddChar.sum_eq_zero_of_ne_one hχ
        simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0,
          mul_zero, sub_zero]
        rw [← Equiv.sum_comp (Equiv.addRight z), Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul]
        ring
      rw [e, norm_mul, AddChar.norm_apply, one_mul]
      exact hreg.fourier χ hχ) a b ha hb
  have h3 : |avg R - r| ≤ ω := by
    have := hreg.translates {0} (by simp)
    simpa using this
  have h4 : |(∑ i, ∑ j, R (a i + b j - z)) / m - m * r| ≤ 2 * ω * M := by
    have e : (∑ i, ∑ j, R (a i + b j - z)) / m - m * r =
        (∑ i, ∑ j, (R (a i + b j - z) - avg R)) / m + m * (avg R - r) := by
      simp only [Finset.sum_sub_distrib]
      simp
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_mul, abs_of_pos hm']
    have h5 : |∑ i, ∑ j, (R (a i + b j - z) - avg R)| / m ≤ ω * M := by
      rw [div_le_iff₀ hm']; exact h2
    have h6 : m * |avg R - r| ≤ M * ω := mul_le_mul hmM h3 (abs_nonneg _) hM.le
    linarith
  unfold prob
  refine mono _ fun σ => ?_
  by_cases hc : 2 * ω * M + t < |∑ i, R (a i + b (σ i) - z) - m * r|
  · rw [ite_eq_left hc, ite_eq_left]
    have := abs_sub_abs_le_abs_sub (∑ i, R (a i + b (σ i) - z) - m * r)
      ((∑ i, ∑ j, R (a i + b j - z)) / m - m * r)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  · rw [ite_eq_right hc]; split_ifs <;> norm_num

/-- **Theorem 5.1.** `a`, `b`, `B` are the labels of the anchors, `H` the set of free slots. If the
partners are assigned by a uniform random permutation then, except with probability at most `δ`,
the groups can be placed so that every slot of `H` is used exactly once. -/
theorem random_extension {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ M0 : ℕ, ∀ (M m : ℕ) [NeZero M] (R : ZMod M → ℝ)
      (H : Finset (ZMod M)) (a b B : Fin m → ZMod M), 2 ∣ M → Reg R r ε →
      (∀ h ∈ H, rep h = h) → #H = 4 * m → ∑ z, |R z - ind H z| ≤ ε * M →
      Function.Injective a → Function.Injective b → Function.Injective B →
      (∀ i j, a i + b j ≠ -1) → (∀ i, rep (B i) ∉ H) → M0 ≤ M →
      prob (unif (Equiv.Perm (Fin m))) (fun σ => ¬ Cov (fun i => a i + b (σ i)) B univ H) ≤ δ := by
  classical
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = r ^ 8 / 100000 := ⟨_, rfl⟩
  have hc0p : 0 < c0 := by rw [hc0]; positivity
  obtain ⟨ε, hε, M1, hext⟩ := extension hr0 hr1 (η := c0 ^ 2 / 4) (by positivity)
  obtain ⟨ω, hω, hω1, hω2⟩ : ∃ ω : ℝ, 0 < ω ∧ 4 * ω ≤ ε ∧ 8 * ω ≤ r :=
    ⟨min (ε / 4) (r / 8), by positivity, by linarith [min_le_left (ε / 4) (r / 8)],
      by linarith [min_le_right (ε / 4) (r / 8)]⟩
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ 2 * c ≤ ε ∧ 4 * c ≤ c0 :=
    ⟨min (ε / 2) (c0 / 4), by positivity, by linarith [min_le_left (ε / 2) (c0 / 4)],
      by linarith [min_le_right (ε / 2) (c0 / 4)]⟩
  refine ⟨ω, hω, fun δ hδ => ?_⟩
  obtain ⟨M2, hexp⟩ := lin_exp_small (γ := c ^ 2 / 32) (by positivity) hδ
  refine ⟨max (max M1 M2) (max ⌈2 / ε⌉₊ ⌈32 / r⌉₊), ?_⟩
  intro M m _ R H a b B h2M hreg hHrep hHc hclose ha hb hB hab hBH hM0
  simp only [max_le_iff] at hM0
  obtain ⟨⟨hM1, hM2⟩, hM3, hM4⟩ := hM0
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hM3' : 2 ≤ ε * M := by
    have := Nat.ceil_le.1 hM3; rwa [div_le_iff₀ hε, mul_comm] at this
  have hM4' : 32 ≤ r * M := by
    have := Nat.ceil_le.1 hM4; rwa [div_le_iff₀ hr0, mul_comm] at this
  have hωM : ω * M ≤ ε * M := by nlinarith
  have hmM : (4 * m : ℝ) ≤ M := by
    have := Finset.card_le_univ H
    rw [hHc, ZMod.card] at this; exact_mod_cast this
  have hm1 : 1 < m := by
    have h1 := sum_ind h2M hHrep
    have h2 : |avg R - r| ≤ ω := by simpa using hreg.translates {0} (by simp)
    have h3 : ∑ z, R z = avg R * M := by simp only [avg]; field_simp
    have h4 : |∑ z, R z - ∑ z, ind H z| ≤ ω * M := by
      rw [← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans hclose
    rw [h1, h3, hHc] at h4
    have h5 := (abs_le.1 h4).2
    have h6 := (abs_le.1 h2).1
    push_cast at h5
    have h7 : (r - ω) * M ≤ avg R * M := by gcongr; linarith
    have h8 : 8 * (ω * M) ≤ r * M := by nlinarith
    have : (1 : ℝ) < m := by nlinarith
    exact_mod_cast this
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hcM : 0 ≤ c * M := by positivity
  let h1 : Fin m → Fin m → ZMod M := fun i j => a i + b j
  let h2 : Fin m → Fin m → ZMod M := fun i j => a i + b j + B i
  have hh1 : ∀ i, Function.Injective (h1 i) := fun i x y h => hb (add_left_cancel h)
  have hh2 : ∀ i, Function.Injective (h2 i) := fun i x y h =>
    hb (add_left_cancel (add_right_cancel h))
  let V : Fin 4 × ZMod M → Equiv.Perm (Fin m) → Prop := fun j σ =>
    if j.1 = 0 then 1 + c * M ≤ hits h1 σ j.2 else
    if j.1 = 1 then 1 + c * M ≤ hits h2 σ j.2 else
    if j.1 = 2 then 2 * ω * M + c * M < |∑ i, R (a i + b (σ i) - j.2) - m * r| else
    m / (2 * c0⁻¹) + c * M ≤ excess h1 c0⁻¹ σ
  have hbase : ∀ D : ℝ, 0 < D → D ≤ 128 →
      2 * exp (-((c * M) ^ 2 / (D * m))) ≤ 2 * exp (-(c ^ 2 / 32 * M)) := by
    intro D hD hD'
    gcongr
    rw [le_div_iff₀ (by positivity)]
    have : D * m ≤ 32 * M := by nlinarith
    calc c ^ 2 / 32 * M * (D * m) ≤ c ^ 2 / 32 * M * (32 * M) := by gcongr
      _ = _ := by ring
  have hV : ∀ j, prob (unif (Equiv.Perm (Fin m))) (V j) ≤ 2 * exp (-(c ^ 2 / 32 * M)) := by
    rintro ⟨k, z⟩
    fin_cases k
    · exact (hits_tail hm0 h1 hh1 z hcM).trans (hbase 32 (by norm_num) (by norm_num))
    · exact (hits_tail hm0 h2 hh2 z hcM).trans (hbase 32 (by norm_num) (by norm_num))
    · exact (avg_tail hω.le hreg hm0 (by linarith) a b ha hb z hcM).trans
        (hbase 32 (by norm_num) (by norm_num))
    · exact (excess_tail hm1 h1 hh1 (inv_pos.2 hc0p) hcM).trans
        (hbase 128 (by norm_num) (by norm_num))
  refine (union_bound _ _ V ?_).trans ((Finset.sum_le_sum fun j _ => hV j).trans ?_)
  · intro σ hσ
    by_contra hcon
    push Not at hcon
    have e1 : ∀ g, (hits h1 σ g : ℝ) < 1 + c * M := fun g => by
      have := hcon (0, g); simpa [V] using this
    have e2 : ∀ g, (hits h2 σ g : ℝ) < 1 + c * M := fun g => by
      have := hcon (1, g); simpa [V] using this
    have e3 : ∀ g, |∑ i, R (a i + b (σ i) - g) - m * r| ≤ 2 * ω * M + c * M := fun g => by
      have := hcon (2, g); simpa [V] using this
    have e4 : excess h1 c0⁻¹ σ < m / (2 * c0⁻¹) + c * M := by
      have := hcon (3, 0)
      have h3 : (3 : Fin 4) ≠ 0 := by decide
      have h4 : (3 : Fin 4) ≠ 1 := by decide
      have h5 : (3 : Fin 4) ≠ 2 := by decide
      simp only [V, h3, h4, h5, if_false, not_le] at this
      exact this
    have hcε : 1 + c * M ≤ ε * M := by nlinarith
    refine hσ (hext M m R H (fun i => a i + b (σ i)) B h2M (hreg.mono (by linarith)) hHrep hHc
      (hclose.trans hωM) (fun i => hab i _) hBH (fun g => (e1 g).le.trans hcε) (fun g => ?_)
      (fun g => (e2 g).le.trans hcε) (fun g => (e3 g).trans (by nlinarith)) (fun S hS => ?_) hM1)
    · have : #(univ.filter fun i => B i = g) ≤ 1 :=
        Finset.card_le_one.2 fun x hx y hy => hB (by simp at hx hy; rw [hx, hy])
      have : (#(univ.filter fun i => B i = g) : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    · have h5 : (#(univ.filter fun i => a i + b (σ i) ∈ S) : ℝ) = ∑ z ∈ S, (hits h1 σ z : ℝ) := by
        simp only [hits_eq]
        rw [Finset.sum_comm, Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq]
      rw [h5, ← hc0]
      refine (sum_hits_le h1 c0⁻¹ σ S).trans ?_
      have h6 : c0⁻¹ * #S ≤ c0 / 4 * M := by
        calc c0⁻¹ * #S ≤ c0⁻¹ * (c0 ^ 2 / 4 * M) := by gcongr
          _ = _ := by field_simp
      have h7 : m / (2 * c0⁻¹) = c0 * m / 2 := by field_simp
      rw [h7] at e4
      nlinarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul]
    push_cast
    exact hexp M hM2

end CubeTiling
