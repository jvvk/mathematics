import LeanProofs.InvolutionGrothendieck.IGBoxes
open IGF
namespace IG

theorem box_rows {n N d j k : ℕ} {w : Inv} (hA : Admissible n N w j k) (hF : FreeLaw N)
    (hd : 1 ≤ d) (hn : d < N) (hm : j = d+1 ∨ k = d+1) (hne : j ≠ d ∧ k ≠ d)
    (hasc : ev w d < ev w (d+1)) : RowProfile N d w (phiMinus N w j) := by
  intro q hq hnot
  have hN : d ≤ N := by omega
  have hA2 := hA
  obtain ⟨hnN, hw, hfix, hj1, hjk, hkn, hevj⟩ := hA2
  obtain ⟨hj, hk⟩ := hne
  have hiff : ∀ p, p ≤ N → ((p,q) ∈ Rset N w (phiMinus N w j) ↔
      inD w j p q ∨ inD w j q p) := fun _ hp => all_boxes hA hF hp hq
  rw [hiff d hN] at hnot
  have hevk : ev w k = j := by
    rw [← hevj]; exact ev_invol hw hj1 (by omega)
  have he : (j = d+1 ∧ ev w (d+1) = k) ∨ (k = d+1 ∧ ev w (d+1) = j) := by exact hm.imp (fun e => ⟨e, by rw [← e, hevj]⟩) (fun e => ⟨e, by rw [← e, hevk]⟩)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨h1,h2⟩
    apply hnot
    rcases he with ⟨e,h⟩|⟨e,h⟩
    · exact Or.inl ⟨d,⟨hd,by omega,by omega,fun s a b => by omega⟩,le_rfl,by omega,h1,by omega⟩
    · have hr := ev_range hw hd hN
      have hi := ev_invol hw hd hN
      exact Or.inr ⟨ev w d,⟨hr.1, by omega, by omega,fun s a b c => by omega⟩,h1,by omega,hi.le,by omega⟩
  · intro hq' h
    rcases (hiff _ hn).1 h with ⟨i,_,a,b,c,f⟩|⟨i,_,a,b,c,f⟩ <;> omega
  · intro hq' h
    apply hnot
    rcases (hiff _ (by omega)).1 h with ⟨i,hi,a,b,c,f⟩|⟨i,hi,a,b,c,f⟩
    · exact Or.inl ⟨i,hi,by omega,by omega,c,f⟩
    · exact Or.inr ⟨i,hi,a,b,by omega,by omega⟩

#print axioms box_rows
end IG
