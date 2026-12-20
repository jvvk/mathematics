import Rings
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def extra (w : Pattern) (b : Bool) (a k : ℤ) (T : ℕ) :=
  if k=0 then swing w b (a-reachR 0 T) (a+reachR 0 T) else 0
def carry (b : Bool) (a k : ℤ) (T : ℕ) (w : Pattern) :=
  ENNReal.ofReal (Real.exp (scaleAt T/4*extra w b a k T))
lemma extra_pos (w : Pattern) (b : Bool) (a k : ℤ) (T : ℕ) : 0 ≤ extra w b a k T := by
  unfold extra; split; exact swing_pos ..; exact le_rfl
lemma carry_ge (b : Bool) (a k : ℤ) (T : ℕ) (w : Pattern) : 1 ≤ carry b a k T w := by
  unfold carry
  rw [←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
    (mul_nonneg (by unfold scaleAt; positivity) (extra_pos ..)))
lemma carry_zero (b : Bool) (a k : ℤ) (w : Pattern) : carry b a k 0 w = 1 := by
  simp [carry,scaleAt]
lemma scale_small {T : ℕ} (h : 1 ≤ T) : |4*scaleAt T| ≤ 1 := by
  have u : (1:ℝ) ≤ T := by exact_mod_cast h
  unfold scaleAt
  rw [abs_of_nonneg (by positivity),←mul_div_assoc,div_le_iff₀ (by linarith)]
  linarith
lemma scale_width {T : ℕ} (h : 1 ≤ T) : (scaleAt T)^2 * (320*T^2) ≤ 1 := by
  have : 0 < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  unfold scaleAt; field_simp; norm_num
lemma flat_cost (p q : Bias) (b : Bool) (a : ℤ) {T U : ℕ} (h : 1 ≤ T)
    (e : U=0 ∨ T=2*U) :
    ∃ F, Cost p q (shell b a 0 T U) F (ceilingCost^2) ∧
    ∀ w, carry b a 0 T w * carry b a 0 T w ≤ F w * carry b a 0 U w := by
  let l := a-reachR 0 T
  let r := a+reachR 0 T
  let i := a-reachR 0 U
  let j := a+reachR 0 U
  have u : reachR 0 U ≤ reachR 0 T := by
    simp only [reachR,ite_true]
    have : U ≤ T := by omega
    gcongr
  have z : 0 ≤ reachR 0 U := by simp [reachR]
  have li : l ≤ i := by unfold l i; omega
  have ij : i ≤ j := by unfold i j; omega
  have jr : j ≤ r := by unfold j r; omega
  have d : (r:ℝ)-l = 320*T^2 := by unfold r l reachR; simp; ring
  have c (x y : ℤ) (v : l ≤ x) (w : y ≤ r) (t : x ≤ y) :=
    toll_cost p q b t (scale_small h)
      ((mul_le_mul_of_nonneg_left (show (y:ℝ)-x ≤ 320*T^2 by
        rw [←d]; gcongr) (sq_nonneg (scaleAt T))).trans (scale_width h))
  have f := (c l i le_rfl (ij.trans jr) li).mul (c j r (li.trans ij) le_rfl jr) (seg_sep (Or.inl ij))
  refine ⟨_,f.extend ?_ (sq ceilingCost).symm.le,?_⟩
  · intro o k
    change o ∈ segment b l r ∧ o ∉ segment b i j
    rcases k with ⟨g,t,v⟩|⟨g,t,v⟩ <;>
      exact ⟨⟨g,by omega,by omega⟩,fun ⟨_,w,y⟩ => by omega⟩
  intro w
  have s : 0 ≤ scaleAt T := by unfold scaleAt; positivity
  have a₁ := swing_toll w b s li
  have a₂ := swing_toll w b s jr
  have a₃ : scaleAt T/2*swing w b i j ≤ scaleAt U/4*swing w b i j := by
    rcases e with e|e
    · have y : i=j := by simp [i,j,reachR,e]
      have m : swing w b i j ≤ 0 := by
        refine swing_le ij fun x z l r p q => ?_
        simp [show x=z by omega]
      rw [le_antisymm m (swing_pos ..)]; simp
    · rw [show scaleAt T/2=scaleAt U/4 by rw [e]; unfold scaleAt; push_cast; ring]
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' a₁ a₂) le_rfl)
  unfold carry
  simp only [extra,ite_true,←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  change scaleAt T/4*swing w b l r + scaleAt T/4*swing w b l r ≤ _ + scaleAt U/4*swing w b i j
  linarith [mul_le_mul_of_nonneg_left (split_swing w b li (ij.trans jr)) s,
    mul_le_mul_of_nonneg_left (split_swing w b ij jr) s]
#print axioms flat_cost
end Corner.Bands

