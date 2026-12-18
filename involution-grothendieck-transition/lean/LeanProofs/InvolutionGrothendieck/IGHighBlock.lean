import LeanProofs.InvolutionGrothendieck.IGRect
import LeanProofs.InvolutionGrothendieck.IGSym

namespace IG
open IGF

theorem high_block {N j k i : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hj : j ≤ N)
    (hvk : ev v j = k) (hjk : j < k) (hi : 1 ≤ i) (hij : i < j)
    (hc : FreeRise v j (ev v i)) (hna : ¬ FreeRise v j i) :
    ∃ s, i < s ∧ s < j ∧ j < ev v s ∧ ev v s < k := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hiN : i ≤ N := by omega
  have hcc : ev v (ev v i) = i := ev_invol hv hi hiN
  have hlt : ev v i < ev v j := by rw [hvk]; omega
  have hex : ∃ s, i < s ∧ s < j ∧ ev v i < ev v s ∧ ev v s < ev v j := by
    by_contra hne
    exact hna ⟨hi, hij, hlt, fun s a1 a2 a3 => hne ⟨s, a1, a2, a3⟩⟩
  obtain ⟨s, his, hsj, hs1, hs2⟩ := hex
  rw [hvk] at hs2
  refine ⟨s, his, hsj, ?_, hs2⟩
  by_contra hle
  push_neg at hle
  have hss : ev v (ev v s) = s := ev_invol hv (by omega) (by omega)
  rcases lt_or_eq_of_le hle with hl | heq
  · exact c4 (ev v s) hs1 hl ⟨by rw [hcc, hss]; omega, by rw [hss, hvk]; omega⟩
  · rw [heq] at hss
    omega

theorem high_clean {j k s : ℕ} {v : Inv} (hvk : ev v j = k) (hs : s < j)
    (hsj : j < ev v s) (hsk : ev v s < k) {p : ℕ} (hp : p < s) :
    ¬ inD v j p j ∧ ¬ inD v j j p := by
  constructor
  · rintro ⟨a, ⟨ha1, ha2, ha3, ha4⟩, hap, hpj, hea, hej⟩
    exact ha4 s (by omega) hs ⟨by omega, by rw [hvk]; exact hsk⟩
  · rintro ⟨a, _, _, hpj, _⟩
    omega

#print axioms high_block
#print axioms high_clean
end IG
