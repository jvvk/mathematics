import Orbit84
import Detect84
import LeanProofs.Commutator84.Labelled
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem tally_count (n : ℕ) :
  (∑ g : G n, ∑ h : G n, tally (cm g h)) = fact n * ((Commutator84.Fset n).card : ℚ) := by
  have key : ∀ u : G n, (∑ g : G n, ∑ h : G n,
      (if cg u (finRotate n) = cm g h then (1:ℚ) else 0))
      = ((Commutator84.Fset n).card : ℚ) := by
    intro u
    let e : G n ≃ G n :=
      ⟨fun g => u*g*u⁻¹, fun g => u⁻¹*g*u,
        by intro g; simp [mul_assoc], by intro g; simp [mul_assoc]⟩
    have step : (∑ g : G n, ∑ h : G n, (if finRotate n = cm g h then (1:ℚ) else 0))
        = ∑ g : G n, ∑ h : G n, (if cg u (finRotate n) = cm g h then (1:ℚ) else 0) := by
      refine Fintype.sum_equiv e _ _ (fun g' => ?_)
      refine Fintype.sum_equiv e _ _ (fun h' => ?_)
      have h2 : cm (u*g'*u⁻¹) (u*h'*u⁻¹) = u*(cm g' h')*u⁻¹ := by
        unfold cm; group
      show (if finRotate n = cm g' h' then (1:ℚ) else 0)
        = if cg u (finRotate n) = cm (u*g'*u⁻¹) (u*h'*u⁻¹) then 1 else 0
      rw [h2]
      simp [cg]
    rw [← step]
    have h3 : (∑ g : G n, ∑ h : G n, (if finRotate n = cm g h then (1:ℚ) else 0))
        = ∑ p : G n × G n, (if cm p.1 p.2 = finRotate n then (1:ℚ) else 0) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by
        simp [eq_comm]
    rw [h3, Finset.sum_boole]
    rfl
  calc (∑ g : G n, ∑ h : G n, tally (cm g h))
      = ∑ g : G n, ∑ h : G n, ∑ u : G n,
          (if cg u (finRotate n) = cm g h then (1:ℚ) else 0) := by
        simp only [tally]
    _ = ∑ u : G n, ∑ g : G n, ∑ h : G n,
          (if cg u (finRotate n) = cm g h then (1:ℚ) else 0) := by
        rw [Finset.sum_congr rfl (fun g _ => Finset.sum_comm)]
        rw [Finset.sum_comm]
    _ = fact n * ((Commutator84.Fset n).card : ℚ) := by
        rw [Finset.sum_congr rfl (fun u _ => key u), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, gcard]

end Long
