import SlowLeg
open Set MeasureTheory
noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H : ℤ} {t : ℕ}
lemma fast_half (hp : 0 < p ∧ p < 1) (hh : 0 < H) (ht : 8+24*(t:ℝ) ≤ resistance p H^2) :
    p * success p H t 1 ≤ flux p / resistance p H / 2 := by
  have g := fast hp hh t (i:=1) (by omega) (by omega)
  have l := resistance_pos hp hh
  have r := resistance_pos hp (by decide : (0:ℤ)<1)
  have u : resistance p 1 ≤ 2 := by norm_num [resistance]; linarith
  have k : (resistance p 1)^2 ≤ 4 := by nlinarith
  have e : flux p = p*resistance p 1 := by norm_num [flux,resistance]; ring
  have b : 2*resistance p H*success p H t 1 ≤ resistance p 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos l 2)
    linear_combination 2*g + 2*resistance p 1*k + resistance p 1*ht
  rw [e,le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ l]
  have := hp.1
  linear_combination p*b
lemma excursion_fact (hp : 0 < p ∧ p < 1) (hh : 0 < H) :
    excursionMass p H = flux p / resistance p H * ruin p (H+1) H := by
  have := resistance_pos hp hh
  have := resistance_pos hp (by omega : 0 < H+1)
  unfold excursionMass ruin
  field_simp
theorem slow_lower (P Q : Bias) (b : Bool) (a : ℤ) {d : ℤ} (hd : d=1 ∨ d= -1)
    (hh : 0 < H) (ht : 8+24*(t:ℝ) ≤ resistance (effective P Q b d a) H^2) :
    excursionMass (effective P Q b d a) H / 2 ≤ (law P Q).real (slow b d H a t) := by
  have hp := effective_ok P Q b d a
  have k := (early_bound P Q b a t hd hh).trans (fast_half hp hh ht)
  have l : 0 ≤ ruin (effective P Q b d a) (H+1) H := by
    rw [ruin,sub_nonneg,div_le_iff₀ (resistance_pos hp (by omega : 0 < H+1)),one_mul]
    exact (resistance_inc hp (by omega : H < H+1)).le
  rw [slow_formula P Q b a t hd hh,excursion_fact hp hh]
  linarith [mul_le_mul_of_nonneg_right k l]
lemma even_mass (hp : 0 < p ∧ p < 1) (hh : 2 ≤ H) (he : H%2=0) :
    flux p * (1-p) ≤ (H:ℝ)^2 * excursionMass p H := by
  have k : (2:ℝ) ≤ H := by exact_mod_cast hh
  have t : 0 < (H:ℝ)+2*(1-p) := by linarith
  have l : 0 < (H:ℝ) := by linarith
  have g : resistance p (H+1) = H+2*(1-p) := by
    simp only [resistance,show (H+1)%2 ≠ 0 by omega,ite_false,Int.cast_add,Int.cast_one]; ring
  rw [excursionMass,g,show resistance p H = H by simp [resistance,he]]
  have f := flux_pos hp
  field_simp
  rw [mul_comm (1-p) 2,show 1-(H:ℝ)/((H:ℝ)+2*(1-p)) = 2*(1-p)/((H:ℝ)+2*(1-p)) by field_simp; ring, ←mul_div_assoc,le_div_iff₀ t]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1-p) (by linarith : 0 ≤ (H:ℝ)-2*(1-p))]
#print axioms slow_lower
end Corner.Duration

