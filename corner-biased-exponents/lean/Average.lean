import Transport
open MeasureTheory Set Finset
noncomputable section
namespace Corner
variable {f : ℕ → ℝ}
lemma outgoing (p q : Bias) (n : ℕ) (x : Site) (hf : ∀ k, |f k| ≤ 1) :
    ∑ r ∈ offsets n, send p q f n x (x-r) = weighted p q f origin (exactDiam origin n) := by
  rw [weighted_pull p q f x _ (diam_meas _ _),exact_pull,move_zero,weighted,exact_traffic]
  symm
  apply integral_biUnion_finset
  · exact fun _ _ => traffic_meas _ _ _
  · intro i _ j _ e
    apply Set.disjoint_left.mpr
    intro w a b
    exact e (by simpa using congrArg (fun t => x - t) (anchor_unique a.2 b.2))
  · intro i _
    have m : Measurable (fun w => f (size w x)) :=
      (measurable_of_countable f).comp (size_meas x)
    apply Integrable.integrableOn
    exact (integrable_const (μ:=law p q) (1:ℝ)).mono' m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hf _)
def residue (x : Site) : Site := (x.1%2,x.2%2)
lemma residue_mem (x : Site) : residue x ∈ offsets 1 := by
  rw [offsets,Finset.mem_Icc]
  change (0 ≤ x.1%2 ∧ 0 ≤ x.2%2) ∧ x.1%2 ≤ (↑(1:ℕ):ℤ) ∧ x.2%2 ≤ (↑(1:ℕ):ℤ)
  omega
lemma residue_cancel {x : Site} (hx : x ∈ offsets 1) (r : Site) :
    residue (residue (x-r)+r) = x := by
  rw [offsets,Finset.mem_Icc] at hx
  change (0 ≤ x.1 ∧ 0 ≤ x.2) ∧ x.1 ≤ (↑(1:ℕ):ℤ) ∧ x.2 ≤ (↑(1:ℕ):ℤ) at hx
  ext <;> simp only [residue,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> omega
lemma phase_sum (p q : Bias) (n : ℕ) (r : Site) :
    ∑ x ∈ offsets 1, send p q f n x (x-r) =
    ∑ y ∈ offsets 1, send p q f n (y+r) y := by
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
    rw [send_shift p q f n h x (x-r),show x+u = residue (x-r)+r by unfold u; abel,
      show x-r+u = residue (x-r) by unfold u; abel]
def incoming (p q : Bias) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ y ∈ offsets 1, ∑ r ∈ offsets n, send p q f n (y+r) y
theorem average (p q : Bias) (n : ℕ) (hf : ∀ k, |f k| ≤ 1) :
    incoming p q n f = 4 * weighted p q f origin (exactDiam origin n) := by
  unfold incoming
  rw [sum_comm]
  simp_rw [←phase_sum]
  rw [sum_comm]
  simp_rw [outgoing p q n _ hf]
  rw [sum_const,nsmul_eq_mul,show (offsets 1).card = 4 by decide]
  norm_num
theorem count_intensity (p q : Bias) (n : ℕ) :
    incoming p q n (fun k => (k:ℝ)⁻¹) = 4 * intensity p q n := by
  apply average
  intro k
  by_cases e : k=0
  · simp [e]
  rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)⁻¹)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega))
theorem count_occupied (p q : Bias) (n : ℕ) :
    incoming p q n (fun _ => 1) = 4 * occupied p q n := by
  rw [average p q n (by simp),weighted,setIntegral_one_eq_measureReal]; rfl
#print axioms count_intensity
#print axioms count_occupied
end Corner
