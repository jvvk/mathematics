import Nonvanishing
open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def core (k : ℕ) := {i : Line | i.2.natAbs ≤ k}
lemma local_exit (k : ℕ) : depends (long origin k) (core k) := by
  have h (w v : Pattern) (e : EqOn w v (core k)) (m : w ∉ long origin k) :
      v ∉ long origin k := by
    have l := loop_of_finite ((finite_iff w origin).mpr ⟨k,m⟩)
    have a := l.transfer (v:=v) (by
      intro z hz y
      have r : boxDist z origin ≤ k :=
        le_of_not_gt fun t => m ⟨z,origin,(l.mem z).mp hz,self _ _,t⟩
      simp only [boxDist,origin,sub_zero,max_le_iff] at r
      have i := e (show (true,z.1) ∈ core k from r.1)
      have j := e (show (false,z.2) ∈ core k from r.2)
      simp only [edge,vertical,horizontal,i,j])
    rintro ⟨x,y,hx,hy,d⟩
    exact m ⟨x,y,(l.mem x).mp ((a.mem x).mpr hx),(l.mem y).mp ((a.mem y).mpr hy),d⟩
  intro w v e
  exact not_iff_not.mp ⟨h w v e,h v w e.symm⟩
lemma narrow_dep (b : Bool) (x : ℤ) (t : ℕ) (D : ℝ) :
    depends (narrow b x t 0 D) (strip b x (x+2*t)) := by
  intro w v e
  have h := shift_diff e (j:=x+2*t) (by omega) le_rfl
  simp only [narrow,mem_ofPred_eq,←Int.cast_sub,h]
lemma small_cost {p q : Bias} {B : ℝ} {M : ℕ} (v : config p q B M) :
    Real.exp (-B) ≤ 1/4096 := by
  have a := ceiling_pos
  have b : 1 ≤ (1+ceilingCost)^2 := by nlinarith
  apply le_trans _ v.2.2.1
  exact le_trans (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith : 1 ≤ 2+4*ceilingCost))
    (le_mul_of_one_le_right (charge_pos _).le b)
#print axioms local_exit
end Corner.Bands

