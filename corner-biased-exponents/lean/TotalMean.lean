import MeanBox
import GreenRecurrence
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner
def endpoints (b : Bool) : Bounds ≃ ℤ × ℤ where
  toFun c := (c b, c (!b))
  invFun z u := if u = b then z.1 else z.2
  left_inv c := by funext u; cases u <;> cases b <;> simp
  right_inv z := by cases b <;> simp
def preCount (d : ℤ) (a : Bounds) (h : ℕ) (w : Pattern) :=
  ∑' c : Bounds, counted (fixedPair d h a c) (fun v => total v d a c h) w
lemma two_sums {f g : ℤ → ℝ} {x y : ℝ} (b : Bool)
    (u : HasSum f x) (v : HasSum g y) (p : ∀ i, 0 ≤ f i) (q : ∀ i, 0 ≤ g i) :
    HasSum (fun c : Bounds => f (c b)*g (c (!b))) (x*y) := by
  apply ((endpoints b).hasSum_iff (f := fun z => f z.1 * g z.2)).mpr
  exact joint_sum (fun z => mul_nonneg (p z.1) (q z.2)) (fun i => v.mul_left (f i)) (u.mul_right y)
set_option maxHeartbeats 800000 in
lemma side_sum (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1) (a : Bounds)
    {h j : ℕ} (hj : j<h) :
    let x := effective p q b d (a b)
    let y := effective p q (!b) d (a (!b))
    HasSum (fun c => sideMean p q b d h a c (h-j))
      (excursionMass x h * excursionMass y h * (Mesh.traverse y h j * Mesh.visit x h (h-j))) := by
  intro x y
  have u := visit_mean_sum p q b (a b) hd (by omega : 0<h-j) (by omega : h-j ≤ h)
  have v := step_mean_sum p q (!b) (a (!b)) hd hj
  rw [show excursionMass x h * excursionMass y h * (Mesh.traverse y h j * Mesh.visit x h (h-j)) =
    excursionMass x h * Mesh.visit x h (h-j) * (excursionMass y h * Mesh.traverse y h j) by rw [mul_comm (Mesh.traverse ..),mul_mul_mul_comm]]
  unfold sideMean
  rw [show (h:ℤ)-(j:ℤ) = ↑(h-j) by omega, show (h:ℤ)-↑(h-j) = j by omega]
  exact two_sums (f:=fun c => visitMean p q b d h (a b) c ↑(h-j))
    (g:=fun c => stepMean p q (!b) d h (a (!b)) c j) b u v (fun _ => sum_nonneg fun _ _ => measureReal_nonneg)
    (fun _ => sum_nonneg fun _ _ => measureReal_nonneg)
lemma half_sum (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1) (a : Bounds) (h : ℕ) :
    let x := effective p q b d (a b)
    let y := effective p q (!b) d (a (!b))
    HasSum (fun c => ∑ j ∈ range h, sideMean p q b d h a c (h-j))
      (excursionMass x h * excursionMass y h * Mesh.rawHalf y x h) := by
  intro x y
  rw [Mesh.rawHalf,mul_sum]
  exact hasSum_sum fun j hj => side_sum p q b hd a (mem_range.mp hj)
theorem preCount_mean (p q : Bias) {d : ℤ} (hd : d=1 ∨ d= -1) (a : Bounds) (h : ℕ) :
    let x := effective p q true d (a true)
    let y := effective p q false d (a false)
    Mean p q (preCount d a h) (excursionMass x h * excursionMass y h * Mesh.rawTotal x y h) := by
  intro x y
  have t := half_sum p q true hd a h
  have f := half_sum p q false hd a h
  simp only [Bool.not_true,Bool.not_false] at t f
  rw [Mesh.rawTotal,add_comm,mul_add]
  nth_rw 2 [mul_comm (excursionMass x h) (excursionMass y h)]
  unfold preCount
  refine Mean.sum (fun c => ?_) (fun c => add_nonneg
    (sum_nonneg fun _ _ => side_pos ..) (sum_nonneg fun _ _ => side_pos ..)) (t.add f)
  apply Mean.replace (Mean.plus
    (Mean.finite (range h) (fun j _ => side_integral p q true d h a c (h-j))
      (fun _ _ => side_pos ..))
    (Mean.finite (range h) (fun j _ => side_integral p q false d h a c (h-j))
      (fun _ _ => side_pos ..))
    (sum_nonneg fun _ _ => side_pos ..) (sum_nonneg fun _ _ => side_pos ..))
  intro w
  by_cases e : w ∈ fixedPair d h a c
  · simp only [counted,Set.indicator_of_mem e,total,Nat.cast_sum,Nat.cast_add,←sum_add_distrib]
    refine sum_bij' (fun i _ => ((h:ℤ)-i).toNat) (fun j _ => (h:ℤ)-j)
      ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_range,mem_Icc] <;> intros <;>
      try omega
    rename_i i hi
    rw [show (↑h:ℤ) - ↑((↑h:ℤ)-i).toNat = i by omega]
    rfl
  · simp [counted,e]
#print axioms preCount_mean
end Corner
