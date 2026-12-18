import LeanProofs.InvolutionGrothendieck.IGArcSixGeneral
import LeanProofs.InvolutionGrothendieck.IGTauOff
import LeanProofs.InvolutionGrothendieck.IGTauComplete
import LeanProofs.InvolutionGrothendieck.IGSym

set_option maxHeartbeats 6000000

namespace IG
open IGF

theorem six_aux {N : ℕ} {g v : Inv} {i j c k : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjc : j < c) (hck : c < k)
    (hgi : ev g i = k) (hgj : ev g j = c) (hgc : ev g c = j) (hgk : ev g k = i)
    (hvi : ev v i = c) (hvc : ev v c = i) (hvj : ev v j = k) (hvk : ev v k = j)
    (hoff : ∀ r, 1 ≤ r → r ≤ N → r ≠ i → r ≠ j → r ≠ c → r ≠ k → ev g r = ev v r)
    (q : ℕ) :
    ∀ p, p ≤ N → crk g p q = crk v p q +
      (if (i ≤ p ∧ p < j ∧ c ≤ q ∧ q < k) ∨ (c ≤ p ∧ p < k ∧ i ≤ q ∧ q < j) then 1 else 0) := by
  intro p
  induction p with
  | zero =>
    intro _
    rw [crk_zero_left, crk_zero_left]
    split_ifs with h <;> omega
  | succ p ih =>
    intro hp
    have ih := ih (by omega)
    rw [crk_succ, crk_succ]
    by_cases a1 : p + 1 = i
    · rw [show ev g (p+1) = k by rw [a1]; exact hgi,
        show ev v (p+1) = c by rw [a1]; exact hvi]
      split_ifs at ih ⊢ <;> omega
    by_cases a2 : p + 1 = j
    · rw [show ev g (p+1) = c by rw [a2]; exact hgj,
        show ev v (p+1) = k by rw [a2]; exact hvj]
      split_ifs at ih ⊢ <;> omega
    by_cases a3 : p + 1 = c
    · rw [show ev g (p+1) = j by rw [a3]; exact hgc,
        show ev v (p+1) = i by rw [a3]; exact hvc]
      split_ifs at ih ⊢ <;> omega
    by_cases a4 : p + 1 = k
    · rw [show ev g (p+1) = i by rw [a4]; exact hgk,
        show ev v (p+1) = j by rw [a4]; exact hvk]
      split_ifs at ih ⊢ <;> omega
    rw [hoff (p+1) (by omega) hp a1 a2 a3 a4]
    split_ifs at ih ⊢ <;> omega

theorem six_rank {N i j c k : ℕ} {v : Inv} (hv : v ∈ allInvs N) (h1 : 1 ≤ i) (hij : i < j) (hjc : j < c) (hck : c < k) (hk : k ≤ N) (hvi : ev v i = c) (hvj : ev v j = k) :
    ∀ p q, p ≤ N → (crk (tau v i j) p q ≠ crk v p q ↔ (i ≤ p ∧ p < j ∧ c ≤ q ∧ q < k) ∨ (c ≤ p ∧ p < k ∧ i ≤ q ∧ q < j)) := by
  intro p q hp
  have hjN : j ≤ N := by omega
  have hg : tau v i j ∈ allInvs N := tau_mem hv h1 hij hjN
  obtain ⟨hgj, hgc⟩ := arc_six_general hv h1 hij hjc hck hk hvi hvj
  have hgk : ev (tau v i j) k = i := mark_value hv h1 hij (by omega) hk hvj (by rw [hvi]; exact hck)
  have hgi : ev (tau v i j) i = k := by
    have := ev_invol hg (a := k) (by omega) hk
    rw [hgk] at this
    exact this
  have hvc : ev v c = i := by
    have := ev_invol hv (a := i) h1 (by omega)
    rw [hvi] at this
    exact this
  have hvk : ev v k = j := by
    have := ev_invol hv (a := j) (by omega) hjN
    rw [hvj] at this
    exact this
  have hoff : ∀ r, 1 ≤ r → r ≤ N → r ≠ i → r ≠ j → r ≠ c → r ≠ k →
      ev (tau v i j) r = ev v r := by
    intro r hr1 hrN a b d e
    exact tau_ev_off hv hr1 hrN a b (by rw [hvi]; exact d) (by rw [hvj]; exact e)
  have key := six_aux (N := N) h1 hij hjc hck hgi hgj hgc hgk hvi hvc hvj hvk hoff q p hp
  by_cases hs : (i ≤ p ∧ p < j ∧ c ≤ q ∧ q < k) ∨ (c ≤ p ∧ p < k ∧ i ≤ q ∧ q < j)
  · rw [if_pos hs] at key
    exact ⟨fun _ => hs, fun _ => by omega⟩
  · rw [if_neg hs] at key
    constructor
    · intro h
      exfalso
      apply h
      omega
    · intro h
      exact absurd h hs

#print axioms six_rank
end IG
