import LeanProofs.InvolutionGrothendieck.IGMono

namespace IG
open IGF

theorem diag_low {N : ℕ} {u : Inv} (hu : u ∈ allInvs N) (hd : 1 ≤ d) (hN : d < N) :
    crk u (d-1) (d-1) = crk u (d-1) (d+1)
      + (if ev u d ≤ d-1 then 1 else 0) + (if ev u (d+1) ≤ d-1 then 1 else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h1 := col_step hu k (by omega) k (by omega)
  have h2 := col_step hu k (by omega) (k+1) (by omega)
  simp only [Nat.add_sub_cancel] at *
  omega

theorem diag_high {N : ℕ} {u : Inv} (hu : u ∈ allInvs N) (hd : 1 ≤ d) (hN : d < N) :
    crk u (d+1) (d+1) = crk u (d-1) (d+1)
      + (if d+1 < ev u d then 1 else 0) + (if d+1 < ev u (d+1) then 1 else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h1 := crk_succ u (k+1) (k+1+1)
  have h2 := crk_succ u k (k+1+1)
  simp only [Nat.add_sub_cancel]
  omega

end IG

#print axioms IG.diag_low
#print axioms IG.diag_high
