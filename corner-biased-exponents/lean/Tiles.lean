import BandPrice
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
structure Tile where
  x : ℤ
  y : ℤ
  r : ℤ
namespace Tile
def area (z : Tile) (b : Bool) := segment b (min z.x z.y-z.r) (max z.x z.y+z.r)
def delay (z : Tile) (b : Bool) (s : ℝ) (w : Pattern) :=
  toll b (z.x-z.r) (z.x+z.r) s w + toll b (z.y-z.r) (z.y+z.r) s w
def diff (z : Tile) (b : Bool) (w : Pattern) := levelDiff w b z.x z.y
def noise (z : Tile) (b : Bool) (w : Pattern) :=
  swing w b (z.x-z.r) (z.x+z.r) + swing w b (z.y-z.r) (z.y+z.r)
lemma delay_cost (p q : Bias) (z : Tile) (b : Bool) {s : ℝ}
    (r : 0 ≤ z.r) (h : |4*s| ≤ 1) (g : s^2*(2*z.r) ≤ 1) :
    Cost p q (z.area b) (z.delay b s) (ceilingCost+ceilingCost) := by
  have k (x : ℤ) := toll_cost p q b (l:=x-z.r) (r:=x+z.r) (by omega) h
    (by push_cast; linarith)
  apply ((k z.x).plus (k z.y)).extend _ le_rfl
  exact union_subset (seg_sub (by omega) (by omega)) (seg_sub (by omega) (by omega))
lemma delay_ge (z : Tile) (b : Bool) (w : Pattern) {s : ℝ} (h : 0 ≤ s) (r : 0 ≤ z.r) :
    ENNReal.ofReal (Real.exp (s/4*z.noise b w)) ≤ z.delay b s w := by
  unfold delay noise
  rcases le_total (swing w b (z.x-z.r) (z.x+z.r)) (swing w b (z.y-z.r) (z.y+z.r)) with k|k
  · refine le_add_left (le_trans ?_ (swing_toll w b h (by omega)))
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left k h]
  · refine le_add_right (le_trans ?_ (swing_toll w b h (by omega)))
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left k h]
lemma diff_local (z : Tile) (b : Bool) (r : 0 ≤ z.r) {w v : Pattern} (k : EqOn w v (z.area b)) :
    z.diff b w = z.diff b v :=
  diff_in b (by omega) (by omega) (by omega) (by omega) k
end Tile
def charge (B : ℝ) := Real.exp (-B) * (2+4*ceilingCost)
def fee (b : Bool) (X Y : Tile) (D s B : ℝ) (w : Pattern) :=
  flag (center b X.x X.y Y.x Y.y D) w +
  ENNReal.ofReal (Real.exp (-B))*(1+(X.delay b s w+Y.delay (!b) s w))
lemma fee_cost (p q : Bias) (b : Bool) (X Y : Tile) {D s B : ℝ} (h : |4*s| ≤ 1)
    (r : 0 ≤ X.r) (t : 0 ≤ Y.r) (u : s^2*(2*X.r) ≤ 1) (v : s^2*(2*Y.r) ≤ 1)
    (k : (law p q).real (center b X.x X.y Y.x Y.y D) ≤ Real.exp (-B)) :
    Cost p q (X.area b ∪ Y.area (!b)) (fee b X Y D s B) (charge B) := by
  have g : depends (center b X.x X.y Y.x Y.y D) (X.area b ∪ Y.area (!b)) := by
    intro w v l
    have a := X.diff_local b r (l.mono subset_union_left)
    have c := Y.diff_local (!b) t (l.mono subset_union_right)
    unfold Tile.diff at a c
    simp only [center,mem_ofPred_eq,a,c]
  have m := flag_cost p q (center_meas ..) g k
  have y := (constant p q (zero_le_one' ℝ)).plus ((X.delay_cost p q b r h u).plus
    (Y.delay_cost p q (!b) t h v))
  have l := m.plus (y.scale (Real.exp_pos (-B)).le)
  unfold charge fee
  simpa only [empty_union,union_self,ENNReal.ofReal_one,
    show Real.exp (-B)+(Real.exp (-B))*(1+(ceilingCost+ceilingCost+(ceilingCost+ceilingCost))) =
      Real.exp (-B)*(2+4*ceilingCost) by ring] using l
#print axioms fee_cost
end Corner.Bands

