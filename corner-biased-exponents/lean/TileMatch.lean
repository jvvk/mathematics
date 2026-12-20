import Tiles
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def squared (B T : ℝ) := (1024*B*T)^2
def scaleAt (T : ℝ) := 1/(32*T)
lemma earn {x y : ℝ} {F G : ℝ≥0∞} (u : ENNReal.ofReal (Real.exp x) ≤ F)
    (v : ENNReal.ofReal (Real.exp y) ≤ G) (h : 0 ≤ x+y) : 1 ≤ F*G := by
  apply le_trans _ (mul_le_mul' u v)
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr h)
lemma tile_match (w : Pattern) (b : Bool) (X Y : Tile) (r : 0 ≤ X.r) (t : 0 ≤ Y.r)
    {B T Z : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hz : 0 ≤ Z)
    (m : |(Y.diff (!b) w:ℝ) + X.diff b w| ≤ 10 + X.noise b w + Y.noise (!b) w + Z) :
    1 ≤ fee b X Y (squared B T) (scaleAt T) B w *
      ENNReal.ofReal (Real.exp (scaleAt T/4*Z)) := by
  have k : 0 < T := by linarith
  have hs : 0 < scaleAt T := by unfold scaleAt; positivity
  have zz : 1 ≤ ENNReal.ofReal (Real.exp (scaleAt T/4*Z)) := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
  have c (x : ℝ) (hx : 128*B*T ≤ x) : 0 ≤ -B+scaleAt T/4*x := by
    unfold scaleAt; field_simp; linarith
  by_cases e : w ∈ center b X.x X.y Y.x Y.y (squared B T)
  · apply le_trans _ (le_mul_of_one_le_right' zz)
    rw [fee,flag,indicator_of_mem e]; exact le_self_add
  have big : 1024*B*T < |(Y.diff (!b) w:ℝ) + X.diff b w| := by
    by_contra! g
    apply e
    change ((Y.diff (!b) w:ℝ) + X.diff b w)^2 ≤ (1024*B*T)^2
    exact sq_le_sq.mpr (g.trans (le_abs_self _))
  unfold fee
  have alt : 128*B*T ≤ X.noise b w ∨ 128*B*T ≤ Y.noise (!b) w ∨ 128*B*T ≤ Z := by
    have := one_le_mul_of_one_le_of_one_le hB hT
    by_contra! u; linarith
  rcases alt with g|g|g
  · apply le_trans _ (le_mul_of_one_le_right' zz)
    exact le_add_left (earn le_rfl (le_add_left (le_add_right (X.delay_ge b w hs.le r))) (c _ g))
  · apply le_trans _ (le_mul_of_one_le_right' zz)
    exact le_add_left (earn le_rfl (le_add_left (le_add_left (Y.delay_ge (!b) w hs.le t))) (c _ g))
  · exact earn (le_add_left (le_mul_of_one_le_right' le_self_add)) le_rfl (c _ g)
#print axioms tile_match
end Corner.Bands

