import Repeated
open MeasureTheory Set
noncomputable section
namespace Corner.Bands
open Duration
def half (x : Site) (b : Bool) := lattice x b / 2
lemma round_step (w : Pattern) (b : Bool) (x : ℤ) :
    |(altitude w b x:ℝ) - drift w b (x/2)| ≤ 1 := by
  unfold drift
  have l := alt_step w b x
  have := dx_cases w b x
  have u : |altitude w b x-altitude w b (2*(x/2))| ≤ 1 := by
    rw [abs_le]
    rcases (show 2*(x/2)=x ∨ 2*(x/2)=x-1 by omega) with h|h <;> rw [h] <;> omega
  exact_mod_cast u
lemma score_error (w : Pattern) (b : Bool) (x : Site) {h : ℤ} (e : |score w x-h| ≤ 3) :
    |drift w b (half x b)+drift w (!b) (half x (!b))-h| ≤ 5 := by
  have k : |(altitude w true x.1:ℝ)+altitude w false x.2-h| ≤ 3 := by
    unfold score at e; exact_mod_cast e
  have u := round_step w true x.1
  have v := round_step w false x.2
  rw [abs_le] at k u v ⊢
  cases b <;> simp only [half,lattice,ite_true,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false]
    <;> constructor <;> linarith
lemma transfer_error (z : Tile) (w : Pattern) (b : Bool) (i j : ℤ)
    (a : |i-z.x| ≤ z.r) (c : |j-z.y| ≤ z.r) :
    |(z.diff b w:ℝ)-(drift w b j-drift w b i)| ≤ z.noise b w := by
  rw [abs_le] at a c
  have k := swing_ge w b (by omega : z.x-z.r ≤ i) (by omega : i ≤ z.x+z.r)
    (show z.x-z.r ≤ z.x by omega) (show z.x ≤ z.x+z.r by omega)
  have t := swing_ge w b (by omega : z.y-z.r ≤ j) (by omega : j ≤ z.y+z.r)
    (show z.y-z.r ≤ z.y by omega) (show z.y ≤ z.y+z.r by omega)
  rw [abs_le] at k t ⊢
  unfold Tile.noise Tile.diff levelDiff
  rw [Int.cast_sub]
  unfold drift at *
  constructor <;> linarith
lemma y_error (g : Grid) (w : Pattern) (T : ℕ) (i j : ℤ)
    (u : |i-(g.y+g.k*T^2)| ≤ (if g.k=0 then 160 else 8)*(T:ℤ)^2)
    (v : |j-(g.y+2*g.k*T^2)| ≤ (if g.k=0 then 160 else 8)*(T:ℤ)^2) :
    |((g.Y T).diff (!g.b) w:ℝ)-(drift w (!g.b) j-drift w (!g.b) i)| ≤
      (g.Y T).noise (!g.b) w + extra w (!g.b) g.y g.k T := by
  by_cases k : g.k=0
  · simp only [k,ite_true,mul_zero,zero_mul,add_zero,abs_le] at u v
    have z : (g.Y T).diff (!g.b) w = 0 := by simp [Grid.Y,box,k,Tile.diff,levelDiff]
    rw [z,Int.cast_zero,zero_sub,abs_neg,extra,ite_eq_left k]
    refine le_add_of_nonneg_of_le (add_nonneg (swing_pos ..) (swing_pos ..)) ?_
    simp only [reachR,ite_true]
    exact swing_ge _ _ (by omega) (by omega) (by omega) (by omega)
  · simp only [k,ite_false] at u v
    rw [extra,ite_eq_right k,add_zero]
    apply transfer_error <;> simp only [Grid.Y,box,k,ite_false] <;> assumption
#print axioms y_error
end Corner.Bands

