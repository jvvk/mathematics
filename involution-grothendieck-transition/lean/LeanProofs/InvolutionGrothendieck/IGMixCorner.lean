import LeanProofs.InvolutionGrothendieck.IGMixData

namespace IG
open IGF

theorem mix_theta {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) (hF : FreeLaw N)
    (hdFree : FreeRise v j d) {x : Inv} (hx : x ∈ Kset N v (phiMinus N v j))
    (hpair : (ev x d = d ∧ ev x (d+1) = d+1) ∨ (ev x d = d+1 ∧ ev x (d+1) = d)) :
    theta N d x ∈ Kset N v (phiMinus N v j) := by
  obtain ⟨hxA, hlow, heq⟩ := mem_Kset.mp hx
  have hd1 : 1 ≤ d := M.D.hd
  have hdN : d < N := M.D.hn
  have hθA : theta N d x ∈ allInvs N := theta_mem hxA hd1 hdN
  have hdd : d - 1 + 1 = d := by omega
  have hrow : ∀ q, q ≠ d → crk (theta N d x) d q = crk x d q := by
    intro q hq
    have h1 := crk_theta_row hxA hd1 hdN hq
    have h2 := crk_succ x (d-1) q
    rw [hdd] at h2
    rcases hpair with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b] at h1
      rw [a] at h2
      split_ifs at h1 h2 <;> omega
    · rw [b] at h1
      rw [a] at h2
      split_ifs at h1 h2 <;> omega
  have hcol : ∀ p, p ≤ N → p ≠ d → crk (theta N d x) p d = crk x p d := by
    intro p hp hpd
    have a1 := crk_symm hxA p hp d hdN.le
    have a2 := crk_symm hθA p hp d hdN.le
    have a3 := hrow p hpd
    omega
  have hkey : ∀ p q, p ≤ N → q ≤ N → (p ≠ d ∨ q ≠ d) →
      crk (theta N d x) p q = crk x p q := by
    intro p q hp hq h
    by_cases hp' : p = d
    · have hq' : q ≠ d := by
        rcases h with h | h
        · exact absurd hp' h
        · exact h
      rw [hp']
      exact hrow q hq'
    · by_cases hq' : q = d
      · rw [hq']
        exact hcol p hp hp'
      · exact crk_theta_off hxA hd1 hdN hp hq hp' hq'
  rw [mem_Kset]
  refine ⟨hθA, ?_, ?_⟩
  · intro p q hp hq
    by_cases hc : p = d ∧ q = d
    · obtain ⟨h1, h2⟩ := hc
      rw [h1, h2]
      have hc' := hcol (d-1) (by omega) (by omega)
      have s := crk_succ (theta N d x) (d-1) d
      rw [hdd] at s
      have sv := crk_succ v (d-1) d
      rw [hdd] at sv
      rw [M.fix] at sv
      have hl := hlow (d-1) d (by omega) (by omega)
      split_ifs at s sv <;> omega
    · rw [hkey p q hp hq (by omega)]
      exact hlow p q hp hq
  · intro p q hp hq hnR
    by_cases hc : p = d ∧ q = d
    · exfalso
      apply hnR
      rw [hc.1,hc.2,all_boxes_closed M.D.V hF hdN.le hdN.le]
      have hj := M.hj
      exact Or.inl ⟨d,hdFree,le_rfl,by omega,M.fix.le,by rw [M.D.V.2.2.2.2.2.2]; omega⟩
    · rw [hkey p q hp hq (by omega)]
      exact heq p q hp hq hnR

#print axioms mix_theta
end IG
