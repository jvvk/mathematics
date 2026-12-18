import LeanProofs.InvolutionGrothendieck.IGRegRise
import LeanProofs.InvolutionGrothendieck.IGRegWitness
import LeanProofs.InvolutionGrothendieck.IGFarTransfer
open IGF
namespace IG

theorem regular_step {N d j k : ℕ} {v w : Inv} (D : FarData N d j k v w) (hr : Regular v d j k) (hF : FreeLaw N) :
    StepTD N d (KmFin N v j) (KmFin N w j) := by
  have hjN := D.V.2.2.2.2.1.trans D.V.2.2.2.2.2.1
  apply far_transfer D hF (regular_witness D hr hF)
  intro g
  rw [mem_phiMinus_free_closed hF D.V]
  constructor
  · rintro ⟨i,h,rfl⟩
    have h' := (freeIn_iff_freeRise _ _ _).mp h
    exact ⟨i,h.1,h.2.1,(regular_rise D hr h.1 (h.2.1.le.trans hjN)).mpr h',rfl⟩
  · rintro ⟨i,a,b,h,rfl⟩
    exact ⟨_,(freeIn_iff_freeRise _ _ _).mpr ((regular_rise D hr a (b.le.trans hjN)).mp h),rfl⟩

#print axioms regular_step
end IG
