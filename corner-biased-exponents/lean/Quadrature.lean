import Sums
open Finset
noncomputable section
namespace Corner
namespace Mesh
set_option maxHeartbeats 3000000
def Q (b c d z t : ℝ) := t*(1-t)+z*(b*(1-t)+c*t)+z^2*d
def quartic (a b c d e t : ℝ) := a+b*t+c*t^2+d*t^3+e*t^4
def primitive (a b c d e z R : ℝ) :=
  a*(R/2+z)+b*(R^2/4+z*R/2)+c*(R^3/6+z*R^2/2+z^2*R/3)+
  d*(R^4/8+z*R^3/2+z^2*R^2/2)+e*(R^5/10+z*R^4/2+z^2*2*R^3/3-z^4*4*R/15)
lemma summation (a b c d e z : ℝ) (N : ℕ) :
    z * ∑ j ∈ range N, quartic a b c d e (2*z*j) =
    primitive a b c d e z (2*z*((N:ℝ)-1)) := by
  induction N with
  | zero => simp only [range_zero,sum_empty,Nat.cast_zero,primitive]; ring
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold quartic primitive; ring

def conv (b c d B C D z R : ℝ) :=
  let a := z*b+z^2*d
  let l := 1+z*(c-b)
  let A := Q B C D z R
  let L := 2*R-1+z*(B-C)
  primitive (a*A) (a*L+l*A) (l*L-a-A) (-l-L) 1 z R
theorem convolution (b c d B C D z R : ℝ) (N : ℕ) (h : 2*z*((N:ℝ)-1) = R) :
    z * ∑ j ∈ range N, Q b c d z (2*z*j) * Q B C D z (R-2*z*j) =
    conv b c d B C D z R := by
  unfold conv
  dsimp only
  conv_rhs => arg 7; rw [←h]
  rw [←summation]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold quartic Q
  ring
#print axioms convolution
end Mesh
end Corner
