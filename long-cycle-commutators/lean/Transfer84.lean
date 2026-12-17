import Orbit84
import Sum84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem av_symm {f : G n → ℚ} (hf : ClassFn f) (g h : G n) : av f g h = av f h g := by
  unfold av
  calc ∑ u : G n, f (g * cg u h) = ∑ u : G n, f (h * cg u⁻¹ g) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← hf (h * u⁻¹) (g * cg u h)]
        congr 1
        simp only [cg]
        group
    _ = ∑ u : G n, f (h * cg u g) :=
        Fintype.sum_equiv (Equiv.inv (G n)) _ _ (fun u => by simp)

theorem av_one {f : G n → ℚ} (hf : ClassFn f) (h : G n) : av f 1 h = fact n * f h := by
  unfold av
  unfold ClassFn at hf
  simp only [one_mul, hf]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, gcard]

theorem av_transfer {a b : G n → ℚ} (ha : ClassFn a) (hb : ClassFn b) (g : G n) :
    dot (av a g) b = dot a (av b g⁻¹) := by
  unfold dot av
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_comm.trans ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft (cg u⁻¹ g)) _ _ (fun h => ?_)
  simp only [Equiv.coe_mulLeft]
  have h1 : a (cg u⁻¹ g * h) = a (g * cg u h) := by
    rw [← ha u⁻¹ (g * cg u h)]
    congr 1
    simp only [cg]
    group
  have h2 : g⁻¹ * cg u (cg u⁻¹ g * h) = cg u h := by
    simp only [cg]
    group
  rw [h1, h2, hb]

end Long
