import LeanProofs.InvolutionGrothendieck.IGThreshold

open IGF
namespace IG

/-- Equality of the two faces, in the notation of the paper. -/
theorem threshold_face_eq {N p t : ℕ} {v : Inv} {G : List Inv}
    (ht : ThresholdFace N v G p t) :
    {x : Inv | x ∈ Kset N v G ∧ t < ev x p} =
      {x : Inv | x ∈ Kset N v (FilterAt G p t) ∧ t < ev x p} := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  exact ⟨fun ⟨hx, h⟩ => ⟨ht x hx h,h⟩,
    fun ⟨hx,h⟩ => ⟨Kset_mono_sub (H := FilterAt G p t)
      (fun _ hg => List.mem_of_mem_filter hg) x hx,h⟩⟩

theorem threshold_fixed_or_cross_eq {n N j k p t : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hF : FreeLaw N)
    (hp : p = j ∨ p = k) (ht : t < ev v p)
    (hc : j = k ∨ CrossingRises v j) :
    {x : Inv | x ∈ Kset N v (phiMinus N v j) ∧ t < ev x p} =
      {x : Inv | x ∈ Kset N v (FilterAt (phiMinus N v j) p t) ∧ t < ev x p} :=
  threshold_face_eq (threshold_fixed_or_cross hA hF hp ht hc)

#print axioms threshold_face_eq
#print axioms threshold_fixed_or_cross_eq
end IG
