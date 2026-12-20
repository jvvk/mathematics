import Exit
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Corner
set_option maxHeartbeats 1500000
variable {p q : Bias} {D : Set Pattern}

lemma choice_time (n : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ T : ℕ, 0 < T ∧ 1/12 ≤ subsol (goalHeight n) (startHeight n) T T v := by
  obtain ⟨T,hT⟩ := exists_nat_gt (30*((n:ℝ)+1)^2/v)
  have k : (0:ℝ) < T := lt_trans (by positivity) hT
  have m : 0 < T := by exact_mod_cast k
  refine ⟨T,m,?_⟩
  unfold subsol goalHeight startHeight
  push_cast
  rw [div_self k.ne',sub_add_cancel]
  rw [div_lt_iff₀ hv] at hT
  field_simp
  nlinarith

lemma cap_rays (hd : MeasurableSet D) {B : ℝ} (hb : 0 ≤ B)
    (g : ∀ s, Cap p q D s B) (n : ℕ) (S : Finset Ray) (s : Pins)
    (hs : ∀ r ∈ S, fresh s r n)
    (he : ∀ w ∈ s.area, (∀ r ∈ S, high w r (4*(n:ℤ)+3)) → w ∉ D) :
    Cap p q D s (B*(1-(1/12:ℝ)^S.card)) := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    have z : D ∩ s.area = ∅ := by
      ext w
      exact ⟨fun h => (he w h.2 (by simp) h.1).elim,fun h => h.elim⟩
    simp [Cap,z]
  | @insert r S hr ih =>
    obtain ⟨T,hT,v⟩ := choice_time n (var_pos p q r)
    let d := B*(1-(1/12:ℝ)^S.card)
    have bd : d ≤ B := mul_le_of_le_one_right hb (sub_le_self _ (by positivity))
    have aux : Cap p q D s (B-(B-d)*subsol (goalHeight n) (startHeight n) T T (variance p q r)) := by
      refine cap_hit hd bd g (by unfold goalHeight; omega) hT (by unfold startHeight; omega)
        (by unfold goalHeight startHeight; omega) le_rfl (hs r (Finset.mem_insert_self ..)) ?_
      intro z hz suc
      apply ih
      · intro t ht i hi hm
        rcases hz.2 _ hm with a|⟨j,e⟩
        · exact hs t (Finset.mem_insert_of_mem ht) i hi a
        · exact hr ((line_inj e).1 ▸ ht)
      · intro w hw h
        refine he w (hz.1 hw) ?_
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact high_of_success (suc w hw)
        · exact h t ht
    apply cap_weaken aux
    rw [Finset.card_insert_of_notMem hr,pow_succ]
    have a := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr bd)
    unfold d at *
    linarith

lemma fresh_outside (s : Pins) : ∃ n, ∀ r : Ray, fresh s r n := by
  let N := s.seen.sup fun l => l.2.natAbs
  refine ⟨N+1,?_⟩
  intro r i hi hm
  have t : (line r i).2.natAbs ≤ N := Finset.le_sup (f:=fun l : Line => l.2.natAbs) hm
  unfold line at t
  dsimp only at t
  split at t <;> omega

theorem bad_null (hd : MeasurableSet D)
    (hD : ∀ w ∈ D, ¬ (component w origin).Finite) :
    law p q D = 0 := by
  let ρ := 1-(1/12:ℝ)^(Finset.univ : Finset Ray).card
  have pos : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have lt : ρ < 1 := sub_lt_self _ (by positivity)
  have b (k : ℕ) : ∀ s, Cap p q D s (ρ^k) := by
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
      apply cap_rays hd (pow_nonneg pos k) ih n Finset.univ s (fun r _ => f r)
      intro w _ h hw
      exact hD w hw (closed_walls fun r => h r (Finset.mem_univ _))
  have t : ∀ k : ℕ, (law p q).real D ≤ ρ^k := by
    intro k
    simpa [Cap,Pins.blank,Pins.area] using b k Pins.blank
  rw [←measureReal_eq_zero_iff]
  exact le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one pos lt)
    (Eventually.of_forall t)) measureReal_nonneg

theorem finite_loops (p q : Bias) : law p q allFinite = 1 := by
  have a (x : Site) : ∀ᵐ w ∂law p q, (component w x).Finite := by
    rw [ae_iff]
    have e : {w | ¬(component w x).Finite} = pull x ⁻¹' {w | ¬(component w origin).Finite} := by
      ext w
      simp only [mem_preimage,mem_ofPred_eq,finite_iff]
      simp_rw [←mem_preimage (f:=pull x) (s:=long origin _) (a:=w),long_pull]
    have h : MeasurableSet {w | ¬(component w origin).Finite} := (finite_meas origin).compl
    rw [e,←Measure.map_apply (pull_meas x) h,law_pull]
    exact bad_null (finite_meas origin).compl (fun _ h => h)
  have u : ∀ᵐ w ∂law p q, w ∈ allFinite := ae_all_iff.mpr a
  simpa using measure_congr (show allFinite =ᵐ[law p q] Set.univ from
    u.mono fun w hw => propext ⟨fun _ => trivial,fun _ => hw⟩)
#print axioms finite_loops
end Corner

