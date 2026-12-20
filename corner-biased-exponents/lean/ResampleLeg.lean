import FixedSide
open Set MeasureTheory
noncomputable section
namespace Corner.Duration
theorem resample (p q : Bias) {D E A B : Set Pattern} {S : Set Line} {c : ℝ}
    (cp : 0 ≤ c) (m : MeasurableSet D) (a : MeasurableSet A) (b : MeasurableSet B)
    (da : depends A Sᶜ) (db : depends B Sᶜ) (sub : D ⊆ A)
    (keep : ∀ w ∈ D, ∀ v ∈ A, EqOn w v S → v ∈ D)
    (push : ∀ w ∈ D, ∀ v ∈ B, EqOn w v S → v ∈ E)
    (h : c*(law p q).real A ≤ (law p q).real B) :
    c*(law p q).real D ≤ (law p q).real E := by
  classical
  by_cases e : D.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp e]; simp [measureReal_nonneg]
  obtain ⟨w0,h0⟩ := e
  let f (w : Pattern) : Pattern := fun i => if i ∈ S then w i else w0 i
  have fm : Measurable f := by
    apply Measurable.of_eval (X:=fun _ : Line => Bool)
    intro i
    by_cases g : i ∈ S
    · simp only [f,g,ite_true]; exact measurable_pi_apply i
    · simp only [f,g,ite_false]; exact measurable_const
  have dep : depends (f ⁻¹' D) S := by
    intro w v k
    have eq : f w = f v := by
      funext i
      unfold f
      split
      · exact k (by assumption)
      · rfl
    simp only [mem_preimage,eq]
  have fix (w : Pattern) : EqOn (f w) w S := fun i hi => by simp [f,hi]
  have inc : D ⊆ (f ⁻¹' D) ∩ A := by
    intro w hw
    have va : f w ∈ A := (da (f w) w0 (fun i hi => by simp [f,show i ∉ S from hi])).mpr (sub h0)
    exact ⟨keep w hw (f w) va (fix w).symm,sub hw⟩
  have out : (f ⁻¹' D) ∩ B ⊆ E := fun w hw => push (f w) hw.1 w hw.2 (fix w)
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono inc) cp)
  apply le_trans _ (measureReal_mono out (measure_ne_top (law p q) _))
  rw [disjoint_factor p q (fm m) a dep da disjoint_compl_right,
    disjoint_factor p q (fm m) b dep db disjoint_compl_right,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h measureReal_nonneg
#print axioms resample
end Corner.Duration

