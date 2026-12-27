import LeanProofs.CubeTiling.Pairs
import LeanProofs.CubeTiling.PermConc

/-!
# Many pairs of cells have both partners in a given set
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset RandomTree.Colour Real
open scoped Classical

variable {V : Type} [Fintype V] {opp : V → V}

theorem two_same {x l : V} {w w' v v' : V} (hw : w ≠ x ∧ w ≠ l) (hw' : w' ≠ x ∧ w' ≠ l)
    (hv : v ≠ x ∧ v ≠ l) (hv' : v' ≠ x ∧ v' ≠ l) (h1 : w ≠ w') (h2 : v ≠ v') :
    mprob opp (fun μ => μ x = w ∧ μ l = w') = mprob opp (fun μ => μ x = v ∧ μ l = v') := by
  let s := Equiv.swap w v
  let t := s w'
  let ρ : Equiv.Perm V := Equiv.swap t v' * s
  have hs : ∀ u, u ≠ w → u ≠ v → s u = u := fun u a b => Equiv.swap_apply_of_ne_of_ne a b
  have ht : t ≠ x ∧ t ≠ l := by
    have h : ∀ u, u ≠ w → u ≠ v → w' ≠ u → t ≠ u := fun u a b c e => by
      have : s w' = s u := e.trans (hs u a b).symm
      exact c (s.injective this)
    exact ⟨h x hw.1.symm hv.1.symm hw'.1, h l hw.2.symm hv.2.symm hw'.2⟩
  have hx : ρ x = x := by
    simp only [ρ, Equiv.Perm.mul_apply, hs x hw.1.symm hv.1.symm]
    exact Equiv.swap_apply_of_ne_of_ne ht.1.symm hv'.1.symm
  have hl : ρ l = l := by
    simp only [ρ, Equiv.Perm.mul_apply, hs l hw.2.symm hv.2.symm]
    exact Equiv.swap_apply_of_ne_of_ne ht.2.symm hv'.2.symm
  have hsw : s w = v := Equiv.swap_apply_left _ _
  have hρw : ρ w = v := by
    simp only [ρ, Equiv.Perm.mul_apply, hsw]
    refine Equiv.swap_apply_of_ne_of_ne (fun e => h1 (s.injective ?_)) h2
    rw [hsw]; exact e
  have hρw' : ρ w' = v' := by
    simp only [ρ, Equiv.Perm.mul_apply]; exact Equiv.swap_apply_left _ _
  rw [← mprob_conj (fun μ => μ x = v ∧ μ l = v') ρ]
  congr 1
  funext μ
  have e : ∀ a b c, ρ a = a → ρ b = c → ((cj μ ρ a = c) ↔ (μ a = b)) := fun a b c h1 h2 => by
    have h3 : ρ.symm a = a := by rw [Equiv.symm_apply_eq, h1]
    rw [cj, h3, ← h2]; exact ρ.injective.eq_iff
  exact propext (and_congr (e x w v hx hρw).symm (e l w' v' hl hρw').symm)

/-- Both partners fall into `E`. -/
theorem two_in (hopp : IsPairing opp) (hN : 6 ≤ Fintype.card V) {x l : V} (hxl : x ≠ l) (E : Finset V)
    (hx : x ∉ E) (hl : l ∉ E) :
    ((#E * (#E - 1) : ℕ) : ℝ) / (2 * (Fintype.card V : ℝ) ^ 2) ≤ mprob opp (fun μ => μ x ∈ E ∧ μ l ∈ E) := by
  have hN' : (6 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  let f : V × V → ℝ := fun w => mprob opp (fun μ => μ x = w.1 ∧ μ l = w.2)
  have hEsum : ∑ w ∈ E.offDiag, f w ≤ mprob opp (fun μ => μ x ∈ E ∧ μ l ∈ E) := by
    refine prob_sum_le _ E.offDiag (fun (w : V × V) σ => cj opp σ x = w.1 ∧ cj opp σ l = w.2) _ ?_ ?_
    · rintro w hw σ ⟨a, b⟩
      obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 hw
      exact ⟨a ▸ h1, b ▸ h2⟩
    · rintro σ w - w' - ⟨a, b⟩ ⟨a', b'⟩
      exact Prod.ext (a.symm.trans a') (b.symm.trans b')
  rcases E.offDiag.eq_empty_or_nonempty with he | ⟨w0, hw0⟩
  · have : #E * (#E - 1) = 0 := by
      have := Finset.offDiag_card E
      rw [he, Finset.card_empty] at this
      rw [Nat.mul_sub, mul_one]; exact this.symm
    rw [this]; simp only [Nat.cast_zero, zero_div]; exact mprob_nonneg _
  let R : Finset V := univ.filter fun v => v ≠ x ∧ v ≠ l
  have hER : ∀ w ∈ E.offDiag, w ∈ R.offDiag := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hw
    exact Finset.mem_offDiag.2 ⟨mem_filter.2 ⟨mem_univ _, fun e => hx (e ▸ h1), fun e => hl (e ▸ h1)⟩,
      mem_filter.2 ⟨mem_univ _, fun e => hx (e ▸ h2), fun e => hl (e ▸ h2)⟩, h3⟩
  have hconst : ∀ w ∈ R.offDiag, f w = f w0 := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hw
    obtain ⟨g1, g2, g3⟩ := Finset.mem_offDiag.1 (hER w0 hw0)
    exact two_same (mem_filter.1 h1).2 (mem_filter.1 h2).2 (mem_filter.1 g1).2 (mem_filter.1 g2).2 h3 g3
  have hhalf : 1 / 2 ≤ ∑ w ∈ R.offDiag, f w := by
    have h1 : mprob opp (fun μ => μ x ≠ l) ≤ ∑ w ∈ R.offDiag, f w := by
      refine mprob_exists hopp _ _ fun μ hμ h => ⟨(μ x, μ l), ?_, rfl, rfl⟩
      refine Finset.mem_offDiag.2 ⟨mem_filter.2 ⟨mem_univ _, hμ.ne x, h⟩, mem_filter.2 ⟨mem_univ _,
        fun e => h (by rw [← e, hμ.invol]), hμ.ne l⟩, fun e => hxl ?_⟩
      have : μ (μ x) = μ (μ l) := congrArg μ e
      rwa [hμ.invol, hμ.invol] at this
    have h2 : mprob opp (fun μ => μ x = l) ≤ 1 / 4 := by
      have := match_prob hopp 1 (by omega) {x} (fun _ => l) (by simp) (by
        intro u _ u' hu'; rw [Finset.mem_singleton] at hu'; rw [hu']; exact hxl.symm)
      rw [Finset.card_singleton, pow_one] at this
      refine le_trans (mprob_mono (fun μ _ h => ?_) hopp) (this.trans ?_)
      · intro u hu; rw [Finset.mem_singleton] at hu; rw [hu]; exact h
      · rw [← one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_; push_cast; linarith
    have h3 : (1 : ℝ) ≤ mprob opp (fun μ => μ x = l) + mprob opp (fun μ => μ x ≠ l) := by
      unfold mprob prob mean
      rw [← Finset.sum_add_distrib]
      refine le_trans (unif (Equiv.Perm V)).total.ge (Finset.sum_le_sum fun σ _ => ?_)
      dsimp only
      by_cases h : cj opp σ x = l <;> simp [h]
    linarith
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hhalf
  have hRc : (#R.offDiag : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have : #R.offDiag ≤ Fintype.card V ^ 2 := by
      rw [Finset.offDiag_card, pow_two]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _))
    exact_mod_cast this
  have hf0 : 0 ≤ f w0 := mprob_nonneg _
  have hP0 : 1 / (2 * (Fintype.card V : ℝ) ^ 2) ≤ f w0 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hRc hf0]
  refine le_trans ?_ hEsum
  rw [Finset.sum_congr rfl fun w hw => hconst w (hER w hw), Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
    show #E * #E - #E = #E * (#E - 1) by rw [Nat.mul_sub, mul_one], div_eq_mul_one_div]
  gcongr

/-- The number of `x` in `U` for which `x` and `lf x` have their partners in `E`. -/
def nsel (U E : Finset V) (lf : V → V) (μ : V → V) : ℕ := #(U.filter fun x => μ x ∈ E ∧ μ (lf x) ∈ E)

/-- Changing the pairing at four cells changes `nsel` by at most eight. -/
theorem nsel_change {U E D : Finset V} {lf : V → V} (hlf : Set.InjOn lf U) {μ μ' : V → V}
    (h : ∀ v, v ∉ D → μ v = μ' v) : nsel U E lf μ ≤ nsel U E lf μ' + 2 * #D := by
  have : (U.filter fun x => μ x ∈ E ∧ μ (lf x) ∈ E) ⊆
      (U.filter fun x => μ' x ∈ E ∧ μ' (lf x) ∈ E) ∪ (D ∪ U.filter fun x => lf x ∈ D) := by
    intro x hx
    obtain ⟨a, b⟩ := mem_filter.1 hx
    by_cases h1 : x ∈ D
    · exact mem_union_right _ (mem_union_left _ h1)
    by_cases h2 : lf x ∈ D
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨a, h2⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨a, by rw [← h x h1, ← h _ h2]; exact b⟩)
  have h3 : #(U.filter fun x => lf x ∈ D) ≤ #D :=
    Finset.card_le_card_of_injOn lf (fun x hx => mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2)
      fun x hx y hy e => hlf (mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).1) (mem_coe.2 (mem_filter.1 (mem_coe.1 hy)).1) e
  have h4 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have h5 := Finset.card_union_le D (U.filter fun x => lf x ∈ D)
  unfold nsel; omega

theorem nsel_swap (hopp : IsPairing opp) {U E : Finset V} {lf : V → V} (hlf : Set.InjOn lf U)
    (σ : Equiv.Perm V) (i j : V) :
    |(nsel U E lf (cj opp (σ * Equiv.swap i j)) : ℝ) - nsel U E lf (cj opp σ)| ≤ 8 := by
  let D : Finset V := ({i, j, opp i, opp j} : Finset V).image σ
  have hD : #D ≤ 4 := Finset.card_image_le.trans Finset.card_le_four
  have h : ∀ v, v ∉ D → cj opp (σ * Equiv.swap i j) v = cj opp σ v := by
    intro v hv
    obtain ⟨u, rfl⟩ := σ.surjective v
    have hu : u ∉ ({i, j, opp i, opp j} : Finset V) := fun h => hv (mem_image_of_mem _ h)
    simp only [mem_insert, Finset.mem_singleton, not_or] at hu
    obtain ⟨a, b, c, d⟩ := hu
    have e1 : (σ * Equiv.swap i j).symm (σ u) = u := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a b]
    have e2 : opp u ≠ i := fun e => c (by rw [← e, hopp.invol])
    have e3 : opp u ≠ j := fun e => d (by rw [← e, hopp.invol])
    rw [cj, e1, cj, Equiv.symm_apply_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e2 e3]
  have h1 := nsel_change (E := E) hlf h
  have h2 := nsel_change (E := E) hlf fun v hv => (h v hv).symm
  have h1' : (nsel U E lf (cj opp (σ * Equiv.swap i j)) : ℝ) ≤ nsel U E lf (cj opp σ) + 8 := by
    exact_mod_cast (show _ ≤ _ + 8 by omega)
  have h2' : (nsel U E lf (cj opp σ) : ℝ) ≤ nsel U E lf (cj opp (σ * Equiv.swap i j)) + 8 := by
    exact_mod_cast (show _ ≤ _ + 8 by omega)
  rw [abs_le]; constructor <;> linarith

/-- **Selection.** -/
theorem nsel_tail (hopp : IsPairing opp) (hN : 6 ≤ Fintype.card V) {U E : Finset V} {lf : V → V}
    (hlf : Set.InjOn lf U) (hxl : ∀ x ∈ U, x ≠ lf x) (hUE : ∀ x ∈ U, x ∉ E ∧ lf x ∉ E) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : 2 * M ≤ #U * (((#E * (#E - 1) : ℕ) : ℝ) / (2 * (Fintype.card V : ℝ) ^ 2))) :
    mprob opp (fun μ => (nsel U E lf μ : ℝ) < M) ≤ 2 * exp (-(M ^ 2 / (512 * Fintype.card V))) := by
  have hmean : 2 * M ≤ mean (unif (Equiv.Perm V)) fun σ => (nsel U E lf (cj opp σ) : ℝ) := by
    refine hM.trans ?_
    have := mean_card (opp := opp) U (fun x μ => μ x ∈ E ∧ μ (lf x) ∈ E)
    have e : mean (unif (Equiv.Perm V)) (fun σ => (nsel U E lf (cj opp σ) : ℝ)) =
        ∑ x ∈ U, mprob opp (fun μ => μ x ∈ E ∧ μ (lf x) ∈ E) := by
      rw [← this]; congr 1; funext σ; unfold nsel; congr!
    rw [e, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x hx => two_in hopp hN (hxl x hx) E (hUE x hx).1 (hUE x hx).2
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let Φ : Equiv.Perm (Fin n) ≃ Equiv.Perm V := e.symm.permCongr
  let F : Equiv.Perm V → ℝ := fun σ => (nsel U E lf (cj opp σ) : ℝ)
  have hlip : SwapLip (fun s => F (Φ s)) 8 := by
    intro s i j
    have h1 : Φ (s * Equiv.swap i j) = Φ s * Equiv.swap (e.symm i) (e.symm j) := by
      ext v
      simp only [Φ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.mul_apply]
      congr 2
      by_cases hi : e v = i
      · subst hi; simp
      · by_cases hj : e v = j
        · subst hj; simp
        · have hi' : v ≠ e.symm i := fun h => hi (by rw [h, Equiv.apply_symm_apply])
          have hj' : v ≠ e.symm j := fun h => hj (by rw [h, Equiv.apply_symm_apply])
          rw [Equiv.swap_apply_of_ne_of_ne hi hj, Equiv.swap_apply_of_ne_of_ne hi' hj']
    dsimp only
    rw [h1]; exact nsel_swap hopp hlf _ _ _
  have ht := perm_tail (show 0 < n by omega) (fun s => F (Φ s)) (c := 8) (by norm_num) hlip hM0
  have hmeq : mean (unif (Equiv.Perm (Fin n))) (fun s => F (Φ s)) = mean (unif (Equiv.Perm V)) F :=
    mean_unif_equiv Φ F
  rw [hmeq] at ht
  have hp : mprob opp (fun μ => (nsel U E lf μ : ℝ) < M) ≤
      prob (unif (Equiv.Perm (Fin n))) (fun s => M ≤ |F (Φ s) - mean (unif (Equiv.Perm V)) F|) := by
    have h1 : mprob opp (fun μ => (nsel U E lf μ : ℝ) < M) =
        prob (unif (Equiv.Perm (Fin n))) (fun s => F (Φ s) < M) := by
      unfold mprob prob
      exact (mean_unif_equiv Φ fun σ => if (nsel U E lf (cj opp σ) : ℝ) < M then (1 : ℝ) else 0).symm
    rw [h1]
    refine prob_mono _ fun s hs => ?_
    have : 2 * M ≤ mean (unif (Equiv.Perm V)) F := hmean
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  refine hp.trans (ht.trans (le_of_eq ?_))
  congr 3
  change M ^ 2 / (8 * (n : ℝ) * 8 ^ 2) = _
  congr 1; ring

end CubeTiling
