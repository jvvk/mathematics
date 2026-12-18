import Mathlib
import LeanProofs.InvolutionGrothendieck.IGPair
import LeanProofs.InvolutionGrothendieck.IGRankMoves
import LeanProofs.InvolutionGrothendieck.IGLocalCases
import LeanProofs.InvolutionGrothendieck.IGWLocal

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem WForm.pairK {n N c t l : ℕ} {y : Inv} {G : List Inv}
    (hw : WForm n N c y) (ht1 : c < t) (ht2 : t ≤ n - c)
    (hl : l = if t = n - c then n + 1 else t + 1)
    (hG : ∀ v, v ∈ G ↔ v = tau y t l) :
    (Kset N y G).toFinset = {y, tau y t l} := by
  have hy : y ∈ allInvs N := hw.1
  have hn := hw.2.1
  have h2 := hw.2.2.1
  have hlt : t < l := by
    split_ifs at hl <;> omega
  have hlN : l ≤ N := by
    split_ifs at hl <;> omega
  have hyt : ev y t = t := by
    have e := hw.2.2.2 t (by omega) (by omega)
    rw [if_pos (by omega), if_neg (by omega)] at e
    exact e
  have hyl : ev y l = l := by
    have e := hw.2.2.2 l (by omega) hlN
    by_cases h : t = n - c
    · rw [if_pos h] at hl
      rw [if_neg (by omega)] at e
      exact e
    · rw [if_neg h] at hl
      rw [if_pos (by omega), if_neg (by omega)] at e
      exact e
  have htau := tau_eq_pairUp hlt hyt hyl
  rw [htau] at hG ⊢
  have hne : t ≠ l := by omega
  have hg : pairUp y t l ∈ allInvs N :=
    pairUp_mem hy (by omega) hlt hlN hyt hyl
  have hgt : ev (pairUp y t l) t = l := by
    rw [ev_pairUp hy hne (by omega) (by omega), if_pos rfl]
  have hgl : ev (pairUp y t l) l = t := by
    rw [ev_pairUp hy hne (by omega) hlN, if_neg (by omega), if_pos rfl]
  have hev : ∀ s, 1 ≤ s → s ≤ N → s ≠ t → s ≠ l →
      ev (pairUp y t l) s = ev y s := by
    intro s h1 h2' h3 h4
    rw [ev_pairUp hy hne h1 h2', if_neg h3, if_neg h4]
  refine Kset_single_toFinset hy hg hG ?_ ?_
  · intro p q hp _
    exact bounded_rect_case1_le N y (pairUp y t l) hlt (by omega) hyt hyl hgt hgl hev p q hp
  · intro x hx _ h3
    have heq : ∀ p q, p ≤ N → q ≤ N → ¬ (t ≤ p ∧ p < l ∧ t ≤ q ∧ q < l) →
        crk x p q = crk y p q := by
      intro p q hp hq hnr
      have h := bounded_rect_case1 N y (pairUp y t l) hlt (by omega) hyt hyl hgt hgl hev p q hp
      rw [if_neg hnr] at h
      exact h3 p q hp hq (by omega)
    have hloc := WForm.localB hw hx ht1 ht2 hl heq
    exact local_two_fixed hx hy hg (a := t) (b := l) (by omega) hlt hlN hyt hyl hgt hgl
      (fun i i1 i2 i3 i4 => hloc i i1 i2 i3 i4)
      (fun i i1 i2 i3 i4 => hev i i1 i2 i3 i4)

#print axioms WForm.pairK

end IG
