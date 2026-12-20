import FiniteLoops
import HeightLaw
noncomputable section
namespace Corner
open Set MeasureTheory Filter
theorem positive_unbounded (p q : Bias) (b : Bool) :
    ∀ᵐ w ∂law p q, ∀ M : ℤ, ∃ n : ℕ, M < altitude w b n := by
  apply ae_all_iff.mpr
  intro M
  let D := {w : Pattern | ∀ n : ℕ, altitude w b n ≤ M}
  have hd : MeasurableSet D := by
    unfold D
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le (altitude_meas _ _) measurable_const
  let ρ := (1-(1/12:ℝ)^({(b,true)} : Finset Ray).card)
  have pos : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have lt : ρ < 1 := sub_lt_self _ (by positivity)
  have B (k : ℕ) : ∀ s, Cap p q D s (ρ^k) := by
    induction k with
    | zero =>
      intro s
      rw [pow_zero]
      unfold Cap
      rw [one_mul]
      exact measureReal_mono inter_subset_right
    | succ k ih =>
      intro s
      obtain ⟨n,f⟩ := fresh_outside s
      rw [pow_succ]
      apply cap_rays hd (pow_nonneg pos k) ih (n+M.natAbs) {(b,true)} s
      · intro r _ i hi; exact f r i (by omega)
      intro w _ h g
      obtain ⟨j,_,e,_⟩ := h (b,true) (by simp)
      have u := g j
      rw [alt_pos] at u; omega
  have t : ∀ k : ℕ, (law p q).real D ≤ ρ^k := by
    intro k
    simpa [Cap,Pins.blank,Pins.area] using B k Pins.blank
  rw [ae_iff,←measureReal_eq_zero_iff]
  simp only [not_exists,not_lt]
  exact le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one pos lt)
    (Eventually.of_forall t)) measureReal_nonneg
lemma unbounded_after (p q : Bias) (b : Bool) (a : ℤ) :
    ∀ᵐ w ∂law p q, ∀ M : ℤ, ∃ j : ℤ, a < j ∧ M < altitude w b j := by
  filter_upwards [positive_unbounded p q b] with w hw
  intro M
  obtain ⟨n,g⟩ := hw (max M a)
  have v (j : ℕ) : altitude w b j ≤ j := by
    rw [alt_pos]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [trail_step]; have := step_size w (b,true) j; omega
  exact ⟨n,by have := v n; omega,by omega⟩
#print axioms unbounded_after
end Corner
