import Mathlib
import LeanProofs.InvolutionGrothendieck.IGPlusSupport
import LeanProofs.InvolutionGrothendieck.IGPlusValue
import LeanProofs.InvolutionGrothendieck.IGAdjCutLeft

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem adj_plus_cut {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N)
    (hdesc : ev v (d + 1) < ev v d) (hne : ev v d ≠ d + 1)
    (hmark : j = d ∨ k = d) (hdn : j ≠ d + 1 ∧ k ≠ d + 1) (l : ℕ)
    (hl : FreeOut N v k l) :
    ∀ p, p ≤ d + 1 →
      crk (tau v k l) p (ev v (d + 1)) = crk v p (ev v (d + 1)) := by
  have hA' := hA
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hev⟩ := hA'
  have hek := adm_ev_k hA
  obtain ⟨a1, a2, a3, a4⟩ := adj_plus_free_local hA hdesc hne hmark hdn l hl
  obtain ⟨⟨h1, h2, h3, h4⟩, hlN⟩ := hl
  obtain ⟨hj', hk'⟩ := hdn
  have hjc : j < ev v l := by omega
  intro p hp
  apply crk_eq_of_agree
  intro a ha1 ha2
  by_cases hs : a = k ∨ a = l ∨ a = ev v k ∨ a = ev v l
  · by_cases hkd : k = d
    · have hBd : ev v d = j := by rw [← hkd]; exact hek
      have hall : ev v (d + 1) < k ∧ ev v (d + 1) < l ∧
          ev v (d + 1) < ev v k ∧ ev v (d + 1) < ev v l := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      obtain ⟨b1, b2, b3, b4⟩ := hall
      have hg := tau_support_closed hv h1 h2 hlN hs
      have hvs : ev v a = k ∨ ev v a = l ∨ ev v a = ev v k ∨ ev v a = ev v l := by
        rcases hs with h | h | h | h <;> rw [h]
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · left; exact gen_ev_invol hv (i := k) h1 (by omega)
        · right; left; exact gen_ev_invol hv (i := l) (by omega) hlN
      have t : ev v (d + 1) < ev (tau v k l) a := by
        rcases hg with h | h | h | h <;> omega
      have u : ev v (d + 1) < ev v a := by
        rcases hvs with h | h | h | h <;> omega
      exact iff_of_true t u
    · have hj : j = d := hmark.resolve_right hkd
      have haj : a = j := by
        rcases hs with h | h | h | h <;> omega
      have e1 : ev (tau v k l) j = l :=
        plus_value hv hj1 (by omega) h2 hlN hev hek hjc
      have hvd : ev v d = k := by rw [← hj]; exact hev
      rw [haj, e1, hev]
      constructor <;> intro _ <;> omega
  · push Not at hs
    obtain ⟨s1, s2, s3, s4⟩ := hs
    rw [tau_ev_off hv ha1 (by omega) s1 s2 s3 s4]

#print axioms adj_plus_cut

end IG
