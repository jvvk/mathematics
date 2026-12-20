import Average
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner
lemma sum_exchange {α β : Type} (s : Finset α) (f : α → β → ℝ≥0∞) :
    (∑' x, ∑ a ∈ s, f a x) = ∑ a ∈ s, ∑' x, f a x :=
  Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
lemma phase_budget (p q : Bias) (r : Site) :
    ∑ x ∈ offsets 1, law p q (anchored x (x-r)) =
    ∑ y ∈ offsets 1, law p q (anchored (y+r) y) := by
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
    have k := Measure.map_apply (μ:=law p q) (pull_meas u) (anchor_meas x (x-r))
    rw [law_pull,anchor_pull h,show x+u = residue (x-r)+r by unfold u; abel,
      show x-r+u = residue (x-r) by unfold u; abel] at k
    exact k
theorem anchor_budget (p q : Bias) :
    (∑' x : Site, ∑ y ∈ offsets 1, law p q (anchored x y)) ≤ 4 := by
  have t (y : Site) : (∑' x : Site, law p q (anchored x y)) =
      ∑' r : Site, law p q (anchored (y+r) y) :=
    ((Equiv.addLeft y).tsum_eq (fun x => law p q (anchored x y))).symm
  rw [sum_exchange]
  simp_rw [t]
  rw [←sum_exchange]
  simp_rw [←phase_budget]
  rw [sum_exchange]
  have k (x : Site) : (∑' r : Site, law p q (anchored x (x-r))) ≤ 1 := by
    rw [←measure_iUnion _ (fun r => anchor_meas x (x-r))]
    · exact prob_le_one
    · intro r s ne
      exact Set.disjoint_left.mpr fun _ a b => ne (by
        have eq := anchor_unique a b
        ext <;> simp [Prod.ext_iff] at eq ⊢ <;> omega)
  apply le_trans (sum_le_sum fun x _ => k x)
  rw [sum_const,show (offsets 1).card = 4 by decide]
  norm_num
#print axioms anchor_budget
end Corner

