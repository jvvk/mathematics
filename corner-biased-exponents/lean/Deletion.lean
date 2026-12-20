import PhaseWeights
import Population
open Finset
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1200000
def bitDiff (i j : Bool) : ℕ := if i=j then 0 else 1
def reverseChild (a b : Phase) (h m : ℕ) : Bool :=
  decide ((bitDiff a.1 b.1+bitDiff a.2 b.2)%2 ≠ (h-m)%2)
def indexChild (a b : Phase) (h m : ℕ) :=
  ((bitDiff a.1 b.1)+(if reverseChild a b h m then h+1 else 0))%2
def coeff (p q : ℝ) (a b : Phase) (h m : ℕ) :=
  kernel p q h m (indexChild a b h m) (reverseChild a b h m)
def removed (p q : ℝ) (a : Phase) (W : Phase → ℕ → ℝ) (h m : ℕ) :=
  ∑ b, coeff p q a b h m * W b m
def residualCount (p q : ℝ) (a : Phase) (W : Phase → ℕ → ℝ) (h : ℕ) :=
  edgeCount p q h - ∑ m ∈ range h, removed p q a W h m
def predCount (p q : ℝ) (w : ℕ → ℝ) (h : ℕ) :=
  4*approxB p q h 0 - ∑ m ∈ range h, approxB p q h m * w m
structure SplitMass (W : Phase → ℕ → ℝ) (w : ℕ → ℝ) : Prop where
  pos : ∀ b m, 0 ≤ W b m
  total : ∀ m, ∑ b, W b m = w m
  bound : ∀ h, ∑ m ∈ range h, w m ≤ 4

variable {p q M : ℝ} {W : Phase → ℕ → ℝ} {w : ℕ → ℝ} {h m : ℕ}
lemma SplitMass.nonneg (s : SplitMass W w) (n : ℕ) : 0 ≤ w n :=
  (sum_nonneg fun b _ => s.pos b n).trans_eq (s.total n)
lemma SplitMass.tail (s : SplitMass W w) (n : ℕ) :
    0 ≤ 4-∑ i ∈ range n, w i ∧ 4-∑ i ∈ range n, w i ≤ massSum w n := by
  refine ⟨sub_nonneg.mpr (s.bound n),?_⟩
  rw [complement_sum]
  refine sub_le_sub_left (sum_le_sum fun i hi => ?_) _
  have ⟨l,u⟩ := ratio01 hi
  apply mul_le_of_le_one_left (s.nonneg i)
  unfold overlap
  have g := pow_le_pow_of_le_one l u (by decide : 2 ≤ 3)
  linarith [show 0 ≤ ((i:ℝ)/n)^5 by positivity]
lemma SplitMass.cost (s : SplitMass W w) (n : ℕ) : 1 ≤ budget w n := by
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (by positivity) (s.nonneg i))

lemma one_deletion (s : SplitMass W w) (good : Correct M)
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (a : Phase) (hm : m < h) :
    |removed p q a W h m - approxB p q h m*w m| ≤ err M h m * w m := by
  rw [removed,←s.total,mul_sum,mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [←sub_mul,abs_mul,abs_of_nonneg (s.pos b m)]
  have t : indexChild a b h m ≤ 1 := by unfold indexChild; omega
  exact mul_le_mul_of_nonneg_right (kernel_bound good hp hq hm t (reverseChild a b h m)) (s.pos b m)

lemma deletion_error (s : SplitMass W w) (good : Correct M) (hM : 1 ≤ M)
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (a : Phase) (hh : 0 < h) :
    |residualCount p q a W h - predCount p q w h| ≤
      8*M*mesh h^2 * budget w h := by
  unfold residualCount predCount
  rw [show ∀ x y z t : ℝ, x-y-(z-t)=(x-z)-(y-t) by intros;ring,←sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add (edge_bound good hp hq hh)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm =>
      one_deletion s good hp hq a (mem_range.mp hm)))).trans ?_)
  have e : 4*err M h 0 + ∑ m ∈ range h, err M h m*w m =
      M*mesh h^2*(3 + budget w h + ∑ m ∈ range h, w m) := by
    simp only [err,Nat.cast_zero,budget,mul_assoc,add_mul,one_mul,sum_add_distrib,←mul_sum]
    ring
  rw [e,show 8*M*mesh h^2 * budget w h = M*mesh h^2*(8*budget w h) by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (sq_nonneg _))
  linarith [s.cost h,s.bound h]

lemma pred_formula (p q : ℝ) (w : ℕ → ℝ) (h : ℕ) :
    predCount p q w h = massSum w h/60 + mesh h*corr p q h/24*(4-∑ m ∈ range h,w m) := by
  unfold predCount approxB approx
  rw [complement_sum]
  simp only [Nat.cast_zero,zero_div,add_mul,sum_add_distrib,div_mul_eq_mul_div,←sum_div,←mul_sum]
  rw [show overlap 0 = 1 by unfold overlap;norm_num]
  ring
#print axioms deletion_error
end Corner.Mesh
