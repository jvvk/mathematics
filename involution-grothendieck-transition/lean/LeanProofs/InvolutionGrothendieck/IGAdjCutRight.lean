import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAdjSupport
import LeanProofs.InvolutionGrothendieck.IGSym
import LeanProofs.InvolutionGrothendieck.IGTauComplete

open IGF

namespace IG

theorem crk_desc_eq {N d : ℕ} {g v : Inv} (hg : g ∈ allInvs N) (hv : v ∈ allInvs N)
    (hoff : ∀ a, d + 1 < a → a ≤ N → ev g a = ev v a) {q : ℕ} (hq : q ≤ N) :
    ∀ t p, p + t = N → d + 1 ≤ p → crk g p q = crk v p q := by
  intro t
  induction t with
  | zero =>
    intro p hp _
    have h : p = N := by omega
    rw [h, crk_top hg hq, crk_top hv hq]
  | succ t ih =>
    intro p hp hdp
    have h := ih (p + 1) (by omega) (by omega)
    have h1 := IG.crk_succ g p q
    have h2 := IG.crk_succ v p q
    rw [hoff (p + 1) (by omega) (by omega)] at h1
    split_ifs at h1 h2 <;> omega

theorem adj_cut_right {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hk : k = d + 1) (hjd : j < d) (hd1 : 1 ≤ d) (hd2 : d < N)
    (hdesc : ev v (d + 1) < ev v d) (hne : ev v d ≠ d + 1)
    (i : ℕ) (hi : FreeIn v i j) (hgk : ev (tau v i j) k = i) :
    ∀ p, d - 1 ≤ p → p ≤ d + 1 →
      crk (tau v i j) p (ev v d - 1) = crk v p (ev v d - 1) := by
  have hA' := hA
  have hi' := hi
  have hmk := Adm_mark_inv hA'
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hevj⟩ := hA
  obtain ⟨hi1, hij, hlt, _⟩ := hi
  subst hk
  have hg := tau_mem hv hi1 hij (by omega)
  have hoff : ∀ a, d + 1 < a → a ≤ N → ev (tau v i j) a = ev v a :=
    fun a ha1 ha2 => tau_ev_off hv (by omega) ha2 (by omega) (by omega)
      (by omega) (by omega)
  have hevd := tau_ev_d hA' hd1 hd2 hdesc hne (Or.inr rfl) ⟨by omega, by omega⟩ i hi'
  have hq : ev v d - 1 ≤ N := by
    have := ev_le hv hd1 (by omega : d ≤ N)
    omega
  have hD := crk_desc_eq hg hv hoff hq (N - (d + 1)) (d + 1) (by omega) le_rfl
  have e1 := IG.crk_succ (tau v i j) d (ev v d - 1)
  have e2 := IG.crk_succ v d (ev v d - 1)
  rw [hgk] at e1
  rw [hmk] at e2
  have hDd : crk (tau v i j) d (ev v d - 1) = crk v d (ev v d - 1) := by
    split_ifs at e1 e2 <;> omega
  have hd : d - 1 + 1 = d := by omega
  have e3 := IG.crk_succ (tau v i j) (d - 1) (ev v d - 1)
  have e4 := IG.crk_succ v (d - 1) (ev v d - 1)
  rw [hd] at e3 e4
  rw [hevd] at e3
  have hDm : crk (tau v i j) (d - 1) (ev v d - 1) = crk v (d - 1) (ev v d - 1) := by
    split_ifs at e3 e4 <;> omega
  intro p hp1 hp2
  have hc : p = d - 1 ∨ p = d ∨ p = d + 1 := by omega
  rcases hc with h | h | h
  · rw [h]; exact hDm
  · rw [h]; exact hDd
  · rw [h]; exact hD

#print axioms crk_desc_eq
#print axioms adj_cut_right

end IG
