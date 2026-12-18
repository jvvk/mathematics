import LeanProofs.InvolutionGrothendieck.IGArcSixGeneral
import LeanProofs.InvolutionGrothendieck.IGTailEq
import LeanProofs.InvolutionGrothendieck.IGAdjWitness

namespace IG
open IGF

theorem face_cells {N i d k b c p : ℕ} {v g : Inv} (hv : v ∈ allInvs N) (hg : g ∈ allInvs N)
    (hi : 1 ≤ i) (hid : i < d) (hdk : d+1 < k) (hkn : k ≤ N) (hb : 1 ≤ b) (hbk : b < k)
    (hck : c < k) (hp : d ≤ p) (hpe : p ≤ d+1)
    (hvi : ev v i = c) (hvd : ev v d = k) (hvk : ev v k = d) (hvc : ev v c = i)
    (hgi : ev g i = k) (hgk : ev g k = i)
    (hsix : d < c → ev g d = c ∧ ev g c = d)
    (hoff : ∀ a, 1 ≤ a → a ≤ N → a ≠ i → a ≠ d → a ≠ c → a ≠ k → ev g a = ev v a)
    (hblock : i < b → b ≤ d → d+1 < c) :
    crk g p (b-1) = crk v p (b-1) := by
  by_cases hcase : i < b ∧ b ≤ d
  · have hc : d+1 < c := hblock hcase.1 hcase.2
    have h1 := crk_symm hg p (by omega) (b-1) (by omega)
    have h2 := crk_symm hv p (by omega) (b-1) (by omega)
    have h3 : crk g (b-1) p = crk v (b-1) p := by
      apply crk_eq_of_agree (b-1)
      intro a ha1 ha2
      by_cases h : a = i
      · rw [h, hgi, hvi]
        constructor <;> intro _ <;> omega
      · rw [hoff a ha1 (by omega) h (by omega) (by omega) (by omega)]
    omega
  · have hoffq : ∀ a, d < a → a ≤ N → (b-1 < ev g a ↔ b-1 < ev v a) := by
      intro a hda haN
      by_cases hak : a = k
      · rw [hak, hgk, hvk]
        constructor <;> intro _ <;> omega
      · by_cases hac : a = c
        · rw [hac, (hsix (by omega)).2, hvc]
          constructor <;> intro _ <;> omega
        · rw [hoff a (by omega) haN (by omega) (by omega) hac hak]
    exact (crk_tail_eq hg hv hoffq (by omega)) (N-p) p (by omega) hp

#print axioms face_cells
