import ParityLoss
open Set MeasureTheory
noncomputable section
namespace Corner.Bands
open Duration
def eps (M : ℕ) : ℝ := 1/(4*M)
def slack (k : ℤ) : ℤ := if k=0 then 64 else 1
def widthAt (k : ℤ) : ℤ := if k=0 then 160 else 8
def near (n t M : ℕ) (a k : ℤ) (x v : ℝ) :=
  |x*n^2/2-a| ≤ (t:ℝ)^2 ∧ |v*M-k| ≤ (slack k:ℝ)
lemma rounded {n t M T : ℕ} {a k z : ℤ} {x v r : ℝ} {c : ℤ} (hn : 0<n) (hm : 0<M)
    (ht : 1 ≤ t) (u : t ≤ T) (h : near n t M a k x v) (hc : c=1 ∨ c=2)
    (e : r*n^2/2=(c:ℝ)*M*T^2) (v' : |(z:ℝ)/n^2 - (x+v*r)| < eps M*r) :
    |z/2 - (a+c*k*T^2)| ≤ widthAt k*(T:ℤ)^2 := by
  have l : 0 < (n:ℝ)^2 := by positivity
  have p : 0 < (M:ℝ) := by positivity
  have d : (1:ℝ) ≤ T := by exact_mod_cast ht.trans u
  have g : |(z:ℝ)/2 - (x*(n:ℝ)^2/2 + c*(v*M)*T^2)| ≤ (T:ℝ)^2 := by
    have y := mul_lt_mul_of_pos_right v' (half_pos l)
    rw [←abs_of_pos (half_pos l),←abs_mul] at y
    rw [abs_of_pos (half_pos l),mul_comm (eps M),mul_right_comm,eps] at y
    have eq : ((z:ℝ)/n^2 - (x+v*r))*(n^2/2) =
        (z:ℝ)/2 - (x*(n:ℝ)^2/2 + c*(v*M)*T^2) := by
      rw [show (c:ℝ)*(v*M)*T^2 = v*(r*n^2/2) by rw [e]; ring]
      field_simp
    rw [eq,←mul_div_assoc r,e] at y
    refine y.le.trans ?_
    rcases hc with rfl|rfl <;> push_cast <;> field_simp <;> nlinarith
  have f : |((z/2:ℤ):ℝ) - (z:ℝ)/2| ≤ 1 := by
    have k : (z:ℝ) ≤ 2*((z/2:ℤ):ℝ)+1 := by exact_mod_cast (show z ≤ 2*(z/2)+1 by omega)
    have j : 2*((z/2:ℤ):ℝ) ≤ z := by exact_mod_cast (show 2*(z/2) ≤ z by omega)
    rw [abs_le]; constructor <;> linarith
  have q := abs_le.mp h.1
  have i := abs_le.mp h.2
  have w : (t:ℝ)^2 ≤ (T:ℝ)^2 := by gcongr
  have A := mul_le_mul_of_nonneg_right i.1 (sq_nonneg (T:ℝ))
  have B := mul_le_mul_of_nonneg_right i.2 (sq_nonneg (T:ℝ))
  have D : 1 ≤ (T:ℝ)^2 := by nlinarith
  have y : |((z/2:ℤ):ℝ) - ((a:ℝ)+c*k*T^2)| ≤ (widthAt k:ℝ)*(T:ℝ)^2 := by
    rw [abs_le] at g f ⊢
    rcases hc with rfl|rfl <;> by_cases b : k=0 <;>
      simp only [slack,widthAt,b,ite_true,ite_false,Int.cast_zero,Int.cast_one,Int.cast_ofNat] at A B g ⊢ <;>
      constructor <;> linarith only [D,w,A,B,g,f,q]
  exact_mod_cast y
#print axioms rounded
end Corner.Bands

