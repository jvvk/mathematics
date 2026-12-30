import LeanProofs.NgonHalfDisc.MeshLaw
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Envelope
variable {k m : ℕ}

def cutValue (a : Vec (k+1)) (y : Vec k) := ∑ i, X y i*a i
def fraction (a : Vec (k+1)) := V (a 0) (fun i => a i.succ)

lemma fraction_eq (a : Vec (k+1)) :
    fraction a = (law k).real {y | 0 < cutValue a y} := by
  rw [fraction,V]
  congr 1
  ext y
  simp only [pos,mem_ofPred_eq,cutValue,X,div_mul_eq_mul_div,← Finset.sum_div,
    lt_div_iff₀ turn_pos,zero_mul,Fin.sum_univ_succ (fun i => full y i * a i)]
  simp [full,join,mul_comm]

lemma plane_mix (v : Mesh (k+1) m) (z : Vec m) (y : Vec k) :
    plane z (mix v (X y)) = ∑ i, X y i*plane z (v i) := by
  simp only [plane,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,X_sum,one_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← mul_assoc,mul_comm (X y _) (slopeAt _),mul_assoc,← Finset.mul_sum,
    mul_sub (X y _),Finset.sum_sub_distrib,← Finset.sum_mul,X_sum,one_mul]
  rfl

structure Leaf (v : Mesh (k+1) m) (z : Vec m) (a b : Vec (k+1)) (D e : ℝ) : Prop where
  vertices : ∀ i l, 0 ≤ v i l
  center : ∀ l, 0 ≤ z l
  radius : ∀ i, distSq (v i) z ≤ D
  low : ∀ i, a i ≤ value (v i) ∧ value (v i) ≤ a i + e
  high : ∀ i, plane z (v i) ≤ b i ∧ b i ≤ plane z (v i) + e

lemma leaf_point {v : Mesh (k+1) m} {z : Vec m} {a b : Vec (k+1)} {D e : ℝ}
    (h : Leaf v z a b D e) {y : Vec k} (hy : y ∈ simplex k) :
    cutValue a y ≤ value (mix v (X y)) ∧ value (mix v (X y)) ≤ cutValue b y ∧
    cutValue b y - cutValue a y ≤ π^2/2*D+2*e := by
  have H := affine_bounds v (X y) (mix v (X y)) z h.vertices (X_nonneg hy)
    (X_sum _) (fun _ => rfl) h.center
  rw [plane_mix] at H
  refine ⟨le_trans ?_ H.1,le_trans H.2 ?_,?_⟩
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.low i).1 (X_nonneg hy i)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.high i).1 (X_nonneg hy i)
  rw [cutValue,cutValue,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, X y i * (π^2/2*D+2*e) := by
      apply Finset.sum_le_sum; intro i _
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (X_nonneg hy i)
      linarith [(h.low i).2,(h.high i).2,plane_error z (v i),
        mul_le_mul_of_nonneg_left (h.radius i) (by positivity : 0 ≤ π^2/2)]
    _ = _ := by rw [← Finset.sum_mul,X_sum,one_mul]

lemma real_mono {s t : Set (Vec k)} (h : ∀ y ∈ simplex k, y ∈ s → y ∈ t) :
    (law k).real s ≤ (law k).real t := by
  rw [← measureReal_congr (show s ∩ simplex k =ᵐ[law k] s by
    filter_upwards [ae_simplex] with y hy; exact and_iff_left hy)]
  exact measureReal_mono (fun y hy => h y hy.2 hy.1)

def Enclosed (v : Mesh (k+1) m) (r δ l u : ℝ) :=
  portion v r - δ ≤ l ∧ l ≤ portion v 0 ∧ portion v 0 ≤ u ∧ u ≤ portion v (-r) + δ

theorem leaf_bounds {v : Mesh (k+1) m} {z : Vec m} {a b : Vec (k+1)}
    {D e r : ℝ} (h : Leaf v z a b D e) (hr : π^2/2*D+2*e ≤ r) :
    Enclosed v r 0 (fraction a) (fraction b) := by
  rw [Enclosed,fraction_eq,fraction_eq,sub_zero,add_zero]
  refine ⟨real_mono ?_,real_mono ?_,real_mono ?_,real_mono ?_⟩
  · intro y hy ht
    change r < value (mix v (X y)) at ht
    change 0 < cutValue a y
    obtain ⟨_,h₁,h₂⟩ := leaf_point h hy
    linarith
  · intro y hy ht
    exact lt_of_lt_of_le (show 0 < cutValue a y from ht) (leaf_point h hy).1
  · intro y hy ht
    exact lt_of_lt_of_le (show 0 < value (mix v (X y)) from ht) (leaf_point h hy).2.1
  intro y hy ht
  change 0 < cutValue b y at ht
  change -r < value (mix v (X y))
  obtain ⟨h₁,_,h₂⟩ := leaf_point h hy
  linarith
end Ngon.Envelope
