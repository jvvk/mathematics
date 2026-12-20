import RingCharge
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
lemma charge_pos (B : ℝ) : 0 < charge B := by have := ceiling_pos; unfold charge; positivity
lemma factor_pos (B : ℝ) : 0 < factor B := by
  have := charge_pos B; have := ceiling_pos; unfold factor; positivity
def sizeAt (t i : ℕ) := 2^i*t
lemma size_next (t i : ℕ) : sizeAt t (i+1) = 2*sizeAt t i := by unfold sizeAt; ring
namespace Grid
variable {p q : Bias} {B : ℝ} {M T U : ℕ}
lemma carry_step (g : Grid) (w : Pattern) (v : config p q B M) (h : 1 ≤ T)
    (r : w ∈ g.test M T) :
    1 ≤ g.base M T B w * g.debt T w :=
  tile_match w g.b (g.X M T) (g.Y T) (rad_bound ..).1 (rad_bound ..).1 v.1
    (by exact_mod_cast h) (extra_pos ..) r
lemma credit (g : Grid) (v : config p q B M) (h : 1 ≤ T) (l : U=0 ∨ T=2*U) :
    ∃ F, Cost p q (g.annulus M T U) F (factor B) ∧ ∀ w ∈ g.test M T,
       g.debt T w ≤ F w * g.debt U w := by
  have a := g.base_cost v h (show 2*U ≤ T by omega)
  have k := ceiling_pos
  have b := charge_pos B
  by_cases z : g.k=0
  · obtain ⟨f,c,d⟩ := flat_cost p q (!g.b) g.y h l
    have free : (g.Y T).area (!g.b) = ∅ := by
      ext i; simp [Y,z,box,Tile.area,segment,strip]
    have a' : Cost p q (shell g.b g.x M T U) (g.base M T B) (charge B) := by
      refine ⟨a.pos,a.meas,?_,a.bound⟩
      intro w y e
      have E := e.mono (box_shell g.b g.x (M:ℤ) (show 2*U ≤ T by omega)
        (Or.inr (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast v.2.1)))
      have x := (g.X M T).diff_local g.b (rad_bound ..).1 E
      have yy : (g.Y T).diff (!g.b) w = (g.Y T).diff (!g.b) y := by simp [Y,box,z,Tile.diff,levelDiff]
      have dx := ((g.X M T).delay_cost p q g.b (rad_bound ..).1 (scale_small h)
        (rate_width h ..)).localFn w y E
      have dy := ((g.Y T).delay_cost p q (!g.b) (rad_bound ..).1 (scale_small h)
        (rate_width h ..)).localFn w y (by rw [free]; exact Set.eqOn_empty ..)
      have m : w ∈ center g.b (g.X M T).x (g.X M T).y (g.Y T).x (g.Y T).y (squared B T) ↔
          y ∈ center g.b (g.X M T).x (g.X M T).y (g.Y T).x (g.Y T).y (squared B T) := by
        unfold Tile.diff at x yy
        simp only [center,mem_ofPred_eq,x,yy]
      simp only [base,fee,dx,dy,flag,indicator]
      split_ifs <;> first | rfl | tauto
    rw [←z] at c d
    have sep : Disjoint (shell g.b g.x M T U) (shell (!g.b) g.y g.k T U) :=
      (g.cross M T T).mono sdiff_subset sdiff_subset
    refine ⟨_,(a'.mul c sep).extend (Subset.rfl) ?_,?_⟩
    · unfold factor; exact mul_le_mul_of_nonneg_left (by nlinarith) b.le
    intro w e
    have u := g.carry_step w v h e
    calc
      _ ≤ g.base M T B w * g.debt T w * g.debt T w := le_mul_of_one_le_left' u
      _ = g.base M T B w * (g.debt T w * g.debt T w) := mul_assoc .. 
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (d w) _
  · refine ⟨_,a.extend Subset.rfl ?_,?_⟩
    · unfold factor; exact le_mul_of_one_le_right b.le (by nlinarith)
    intro w e
    simpa [debt,carry,extra,z] using g.carry_step w v h e
#print axioms credit
end Grid
end Corner.Bands

