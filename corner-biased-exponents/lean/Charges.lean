import HeightShift
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
def charge (n : ℕ) (x y : Site) := atHeight x n ∩ anchored x y
lemma charge_meas (n : ℕ) (x y : Site) : MeasurableSet (charge n x y) :=
  (height_meas x n).inter (anchor_meas x y)
lemma height_phase (p q : Bias) (n : ℕ) (r : Site) :
    ∑ x ∈ offsets 1, law p q (charge n x (x-r)) =
    ∑ y ∈ offsets 1, law p q (charge n (y+r) y) := by
  apply sum_bij' (fun x _ => residue (x-r)) (fun y _ => residue (y+r))
  · exact fun _ _ => residue_mem _
  · exact fun _ _ => residue_mem _
  · exact fun _ hx => residue_cancel hx r
  · intro y hy; simpa [sub_eq_add_neg] using residue_cancel hy (-r)
  · intro x _
    let u := residue (x-r) - (x-r)
    have h : evenShift u := by
      simp only [evenShift,u,residue,Prod.fst_sub,Prod.snd_sub]
      omega
    have k := Measure.map_apply (μ:=law p q) (pull_meas u) (charge_meas n x (x-r))
    rw [law_pull,charge,Set.preimage_inter,atHeight_pull,move_eq h,anchor_pull h,show x+u = residue (x-r)+r by unfold u; abel,
      show x-r+u = residue (x-r) by unfold u; abel] at k
    exact k
theorem height_budget (p q : Bias) (n : ℕ) :
    (∑' x : Site, ∑ y ∈ offsets 1, law p q (charge n x y)) ≤ ENNReal.ofReal (pop p q n) := by
  have t (y : Site) : (∑' x : Site, law p q (charge n x y)) =
      ∑' r : Site, law p q (charge n (y+r) y) :=
    ((Equiv.addLeft y).tsum_eq (fun x => law p q (charge n x y))).symm
  rw [sum_exchange]
  simp_rw [t]
  rw [←sum_exchange]
  simp_rw [←height_phase]
  rw [sum_exchange]
  have k (x : Site) : (∑' r : Site, law p q (charge n x (x-r))) ≤ law p q (atHeight origin n) := by
    rw [←measure_iUnion _ (fun r => charge_meas n x (x-r))]
    · have j := Measure.map_apply (μ:=law p q) (pull_meas x) (height_meas origin n)
      rw [law_pull,atHeight_pull,move_zero] at j
      rw [j]
      exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)
    · intro r s ne
      exact Set.disjoint_left.mpr fun _ a b => ne (by
        have eq := anchor_unique a.2 b.2
        ext <;> simp [Prod.ext_iff] at eq ⊢ <;> omega)
  apply le_trans (sum_le_sum fun x _ => k x)
  rw [sum_const,show (offsets 1).card = 4 by decide]
  rw [pop,ENNReal.ofReal_mul (by norm_num),ofReal_measureReal,nsmul_eq_mul]
  norm_num
lemma charge_integral (p q : Bias) (n : ℕ) :
    (∫⁻ w, ∑' x : Site, ∑ y ∈ offsets 1, countMark (charge n x y) 1 w ∂law p q) ≤ ENNReal.ofReal (pop p q n) := by
  have k (x y : Site) := unit_mean p q (charge_meas n x y)
  rw [lintegral_tsum (fun x => (Finset.measurable_fun_sum _
    (fun y _ => (k x y).1)).aemeasurable)]
  refine le_trans (le_of_eq (tsum_congr fun x => ?_)) (height_budget p q n)
  rw [lintegral_finsetSum _ (fun y _ => (k x y).1)]
  exact sum_congr rfl fun y _ => (k x y).2.trans ofReal_measureReal
#print axioms charge_integral
end Corner.Mesh
