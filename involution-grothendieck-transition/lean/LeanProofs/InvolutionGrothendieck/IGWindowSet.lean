import LeanProofs.InvolutionGrothendieck.IGWindows
namespace IG
open IGF

theorem window_set {n N j k p q : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hF : FreeLaw N) (hp : p ≤ N) (hq : q ≤ N) :
    (p,q) ∈ Rset N v (phiMinus N v j) ↔ ∃ i, FreeRise v j i ∧ Window i (ev v i) j k p q := by
  rw [all_boxes hA hF hp hq]
  unfold inD Window
  rw [hA.2.2.2.2.2.2]
  constructor
  · rintro (⟨i,h,a,b,c,f⟩|⟨i,h,a,b,c,f⟩)
    · exact ⟨i,h,Or.inl ⟨a,b,c,f⟩⟩
    · exact ⟨i,h,Or.inr ⟨c,f,a,b⟩⟩
  · rintro ⟨i,h,⟨a,b,c,f⟩|⟨a,b,c,f⟩⟩
    · exact Or.inl ⟨i,h,a,b,c,f⟩
    · exact Or.inr ⟨i,h,c,f,a,b⟩

end IG
