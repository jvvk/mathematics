import LeanProofs.InvolutionGrothendieck.IGPadMinus
import LeanProofs.InvolutionGrothendieck.IGPadPlus
import LeanProofs.InvolutionGrothendieck.IGPadSets

namespace IG
open IGF

theorem stable {n N j k : ℕ} {y : Inv} (hy : Admissible n N y j k)
    (hf : FreeLaw (n+1)) (hg : FreeLaw N) :
    ∃ x, Admissible n (n+1) x j k ∧ Pad (n+1) N x = y ∧
      KmFin N y j = (KmFin (n+1) x j).image (Pad (n+1) N) ∧
      KpFin N y k = (KpFin (n+1) x k).image (Pad (n+1) N) := by
  obtain ⟨hnN, hyN, hfix, hj, hjk, hkn, hev⟩ := hy
  have hle : n + 1 ≤ N := hnN
  have ht : FixTail (n+1) N y := by
    intro a ha haN
    exact hfix a (by omega) haN
  obtain ⟨x, hx, hpx⟩ := unpad hle hyN ht
  obtain ⟨_, hag, _⟩ := pad_inv (N := N) hle hx
  rw [hpx] at hag
  have hxa : Admissible n (n+1) x j k := by
    refine ⟨Nat.lt_succ_self n, hx, ?_, hj, hjk, hkn, ?_⟩
    · intro i hi hin
      have h1 : 1 ≤ i := by omega
      have := hag i h1 hin
      rw [this]
      exact hfix i hi (le_trans hin hle)
    · have h1 : 1 ≤ j := hj
      have hjn : j ≤ n + 1 := by omega
      rw [hag j h1 hjn]
      exact hev
  have hya : Admissible n N y j k :=
    ⟨hnN, hyN, hfix, hj, hjk, hkn, hev⟩
  refine ⟨x, hxa, hpx, ?_, ?_⟩
  · exact pad_sets hle hyN ht hag (minus_match hxa hya hag hf hg)
  · exact pad_sets hle hyN ht hag (plus_match hxa hya hag hf hg)

end IG

#print axioms IG.stable
