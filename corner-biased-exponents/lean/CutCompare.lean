import CutExtension
open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
theorem compare (p q : Bias) (f : Cut) (b l : Bool) (o : Option Site)
    {n m : ℕ} {K : ℝ} (h : 10 ≤ f.H) (a : n ≤ m) (r : n%2=m%2)
    (dif : (m:ℝ)-n ≤ K*(f.H:ℝ)^2)
    (pos : ∀ x, o=some x → chosen l (view b x).2 f.y) :
    Real.exp (-(256*K)) * (law p q).real (f.ticket b l n o) ≤
      (law p q).real (f.ticket b l m o) := by
  by_cases z : (f.ticket b l n o).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp z]; simp [measureReal_nonneg]
  obtain ⟨w,t⟩ := z
  have u := t.2.1.1
  have v := t.2.1.2.1
  simp only [start,stop,Bool.not_eq_self,ite_false] at u v
  have j (k : ℕ) (ha : n ≤ k) : l=false → f.tip l k ≤ f.y := by
    rintro rfl; simp [low,tip] at u ⊢; omega
  refine resample p q (Real.exp_pos _).le (ticket_meas ..) (leg_meas ..) (leg_meas ..)
    (leg_dep b l f.d f.H _ f.y (j n le_rfl)) (leg_dep b l f.d f.H _ f.y (j m a))
    (fun _ hw => hw.2.2.1) (fun _ hw _ hv e => extend hw le_rfl rfl pos e hv)
    (fun _ hw _ hv e => extend hw a r pos e hv) ?_
  have g := t.2.2.1
  have hp : 10 ≤ (f.H:ℤ) := by omega
  have hd := t.1.1
  have sub (x y : ℕ) (e : (y:ℤ)-x=(m:ℤ)-n) : (y:ℝ)-x ≤ K*((f.H:ℤ):ℝ)^2 := by
    rw [show (y:ℝ)-x=(m:ℝ)-n by exact_mod_cast e]; simpa using dif
  cases l <;> simp only [leg,tip,low,high,ite_true,Bool.false_eq_true,ite_false] at u v g ⊢
  · exact first_compare p q hd hp g (by omega) (sub _ _ (by omega)) (by omega) (by omega)
  · exact first_compare p q (by omega) hp g (by omega) (sub _ _ (by omega)) (by omega) rfl
#print axioms compare
end Corner.Duration.Cut

