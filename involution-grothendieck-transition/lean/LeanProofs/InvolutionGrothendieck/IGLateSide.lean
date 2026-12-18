import LeanProofs.InvolutionGrothendieck.IGHighBlock
import LeanProofs.InvolutionGrothendieck.IGTailEq
import LeanProofs.InvolutionGrothendieck.IGFullLocal

namespace IG
open IGF

theorem late_clean {N j k : ℕ} {v x : Inv} (hv : v ∈ allInvs N) (hx : x ∈ allInvs N) (hj1 : 1 ≤ j) (hj : j ≤ N) (hjk : j < k) (hk : k ≤ N) (hvk : ev v j = k) (hxj : j < ev x j)
(dom : ∀ p q, p ≤ N → q ≤ N → crk v p q ≤ crk x p q)
(eq : ∀ p q, p ≤ N → q ≤ N → ¬ inD v j p q → ¬ inD v j q p → crk x p q = crk v p q) :
∀ p, p ≤ N → crk x p j = crk v p j := by
  intro p hp
  rcases Nat.lt_or_ge p j with hpj | hpj
  · by_cases h : ∃ s, p < s ∧ s < j ∧ j < ev v s ∧ ev v s < k
    · obtain ⟨s, hps, hsj, h1, h2⟩ := h
      obtain ⟨a1, a2⟩ := high_clean hvk hsj h1 h2 hps
      exact eq p j hp hj a1 a2
    · push_neg at h
      have claim : ∀ m r, r + m = j → p ≤ r → crk x r j ≤ crk v r j := by
        intro m
        induction m with
        | zero =>
          intro r hr _
          have : r = j := by omega
          rw [this]
          have e := eq j j hj hj (by rintro ⟨a, _, _, h, _⟩; omega) (by rintro ⟨a, _, _, h, _⟩; omega)
          omega
        | succ m IH =>
          intro r hr hpr
          have ih := IH (r+1) (by omega) (by omega)
          rw [crk_succ x r j, crk_succ v r j] at ih
          by_cases c : j < ev v (r+1)
          · have hx' : j < ev x (r+1) := by
              rcases Nat.lt_or_ge (r+1) j with hlt | hge
              · have hk' := h (r+1) (by omega) hlt c
                by_contra hn
                have hne : ev x (r+1) ≠ ev v (r+1) := fun e => hn (by rw [e]; exact c)
                rcases whole_local hv hx hj1 hj hvk eq (a := r+1) (by omega) (by omega) (by omega) (by omega) hne with ⟨_, _, h3, _⟩ | ⟨_, h4, _, _⟩
                · rw [hvk] at h3; omega
                · omega
              · have : r + 1 = j := by omega
                rw [this]; exact hxj
            rw [if_pos c, if_pos hx'] at ih
            omega
          · rw [if_neg c] at ih
            split_ifs at ih <;> omega
      have h1 := claim (j - p) p (by omega) le_rfl
      have h2 := dom p j hp hj
      omega
  · exact eq p j hp hj (by rintro ⟨a, _, _, h, _⟩; omega) (by rintro ⟨a, _, _, h, _⟩; omega)

#print axioms late_clean
end IG
