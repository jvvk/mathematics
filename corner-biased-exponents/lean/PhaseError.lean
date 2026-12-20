import Deletion
open Finset
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1600000
variable {M p q : ℝ} {h : ℕ} {W : Phase → ℕ → ℝ} {w : ℕ → ℝ}
def allowance (w : ℕ → ℝ) (h : ℕ) := massSum w h + budget w h / h
lemma SplitMass.allow (s : SplitMass W w) (n : ℕ) :
    0 ≤ massSum w n ∧ massSum w n ≤ allowance w n :=
  ⟨(s.tail n).1.trans (s.tail n).2,le_add_of_nonneg_right
    (div_nonneg (by linarith [s.cost n]) (by positivity))⟩
lemma pred_bound (s : SplitMass W w) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hh : 0 < h) :
    |predCount p q w h - massSum w h/60| ≤ mesh h*massSum w h := by
  have c : |corr p q h| ≤ 4 := (abs_add_le _ _).trans (by
    linarith [corr_bound hp hh,corr_bound hq hh])
  have g := (mesh_pos hh).le
  rw [pred_formula,add_sub_cancel_left,abs_mul,abs_div,abs_mul,abs_of_nonneg g,
    abs_of_nonneg (s.tail h).1]
  apply mul_le_mul _ (s.tail h).2 (s.tail h).1 g
  rw [abs_of_pos (by norm_num : (0:ℝ)<24),div_le_iff₀ (by norm_num)]
  nlinarith
lemma residual_bound (s : SplitMass W w) (good : Correct M) (hM : 1 ≤ M)
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (a : Phase) (hh : 0 < h) :
    |residualCount p q a W h - massSum w h/60| ≤
      8*M*(mesh h*allowance w h) := by
  refine (abs_sub_le _ (predCount p q w h) _).trans
    ((add_le_add (deletion_error s good hM hp hq a hh) (pred_bound s hp hq hh)).trans ?_)
  have z := mul_nonneg (mesh_pos hh).le (s.allow h).1
  have t := mul_le_mul_of_nonneg_right (show 1 ≤ 8*M by linarith) z
  unfold allowance
  rw [show budget w h / h = mesh h*budget w h by unfold mesh;ring]
  linarith
def normalized (p q : Bias) (a : Phase) (W : Phase → ℕ → ℝ) (h : ℕ) :=
  4*phaseMass p q a h * residualCount (phase p a.1) (phase q a.2) a W h
lemma normalized_bound (s : SplitMass W w) (good : Correct M) (hM : 1 ≤ M)
    (p q : Bias) (a : Phase) (hh : 4 ≤ h) :
    |normalized p q a W h - phaseFactor p q a h/15*massSum w h| ≤
      (8192*M+68)*(mesh h*allowance w h) := by
  have g : 0 < h := by omega
  have u := residual_bound s good hM (phase_ok p a.1) (phase_ok q a.2) a g
  have v := mass_bounds p q a hh
  let X := residualCount (phase p a.1) (phase q a.2) a W h
  have eq : normalized p q a W h - phaseFactor p q a h/15*massSum w h =
      4*phaseMass p q a h*(X-massSum w h/60) +
      (phaseMass p q a h - phaseFactor p q a h)*(massSum w h/15) := by
    unfold normalized X; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (4:ℝ),abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_mul (_ - _), abs_of_nonneg (div_nonneg (s.allow h).1 (by norm_num : (0:ℝ) ≤ 15))]
  have p1 := mul_le_mul (mul_le_mul_of_nonneg_left v.1 (by norm_num : (0:ℝ) ≤ 4)) u
    (abs_nonneg _) (by norm_num)
  have p2 := mul_le_mul v.2 (div_le_div_of_nonneg_right (s.allow h).2 (by norm_num : (0:ℝ) ≤ 15))
    (div_nonneg (s.allow h).1 (by norm_num)) (mul_nonneg (by norm_num) (mesh_pos g).le)
  have t := mul_nonneg (mesh_pos g).le ((s.allow h).1.trans (s.allow h).2)
  unfold X
  linarith
#print axioms normalized_bound
end Corner.Mesh
