import Carry
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
structure Grid where
  b : Bool
  x : ℤ
  y : ℤ
  k : ℤ
  sep : k=0 ∨ 64 ≤ |k|
namespace Grid
def zone (g : Grid) (M T : ℕ) := disk g.b g.x M T ∪ disk (!g.b) g.y g.k T
def annulus (g : Grid) (M T U : ℕ) := shell g.b g.x M T U ∪ shell (!g.b) g.y g.k T U
def X (g : Grid) (M T : ℕ) := box g.x M T
def Y (g : Grid) (T : ℕ) := box g.y g.k T
def test (g : Grid) (M T : ℕ) := {w : Pattern |
  |((g.Y T).diff (!g.b) w:ℝ) + (g.X M T).diff g.b w| ≤
    10 + (g.X M T).noise g.b w + (g.Y T).noise (!g.b) w + extra w (!g.b) g.y g.k T}
def debt (g : Grid) := carry (!g.b) g.y g.k
def base (g : Grid) (M T : ℕ) (B : ℝ) :=
  fee g.b (g.X M T) (g.Y T) (squared B T) (scaleAt T) B
variable {p q : Bias} {B : ℝ} {M T U : ℕ}
lemma cross (g : Grid) (M T U : ℕ) : Disjoint (disk g.b g.x M T) (disk (!g.b) g.y g.k U) :=
  seg_cross .. 
lemma step_disjoint (g : Grid) (M T U : ℕ) : Disjoint (g.annulus M T U) (g.zone M U) := by
  unfold annulus shell zone
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨disjoint_sdiff_left, (g.cross M T U).mono_left sdiff_subset⟩,
    (g.cross M U T).symm.mono_left sdiff_subset,disjoint_sdiff_left⟩
lemma rad_bound (x k : ℤ) (T : ℕ) : 0 ≤ (box x k T).r ∧ (box x k T).r ≤ 8*T^2 := by
  simp only [box]; split <;> constructor <;> first | exact le_rfl | positivity
lemma rate_width (h : 1 ≤ T) (x k : ℤ) :
    (scaleAt T)^2*(2*(box x k T).r) ≤ 1 := by
  have l : ((box x k T).r:ℝ) ≤ 8*T^2 := by exact_mod_cast (rad_bound x k T).2
  exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : 2*((box x k T).r:ℝ) ≤ 320*T^2)
    (sq_nonneg _)) (scale_width h)
lemma base_cost (g : Grid) (v : config p q B M) (h : 1 ≤ T) (l : 2*U ≤ T) :
    Cost p q (g.annulus M T U) (g.base M T B) (charge B) := by
  have k : (g.X M T).x ≤ (g.X M T).y := by
    simp only [X,box]; nlinarith [show 0 ≤ (M:ℤ)*T^2 by positivity]
  have m : ((g.X M T).y-(g.X M T).x).toNat = M*T^2 := by
    simp only [X,box,show g.x+2*(M:ℤ)*T^2-(g.x+M*T^2)=M*(T:ℤ)^2 by ring]
    rw [←Nat.cast_pow]; omega
  have d : 128 ≤ squared B T := by
    have j : 1 ≤ (T:ℝ) := by exact_mod_cast h
    have w := one_le_mul_of_one_le_of_one_le v.1 j
    unfold squared; nlinarith
  have a := center_bound p q g.b _ _ (g.Y T).x (g.Y T).y k d
  rw [m] at a
  apply (fee_cost p q g.b (g.X M T) (g.Y T) (scale_small h) (rad_bound ..).1 (rad_bound ..).1
    (rate_width h ..) (rate_width h ..) (a.trans (v.2.2.2 g.b T h))).extend _ le_rfl
  exact union_subset_union (box_shell _ _ _ l (Or.inr (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast v.2.1))) (box_shell _ _ _ l g.sep)
#print axioms base_cost
end Grid
end Corner.Bands

