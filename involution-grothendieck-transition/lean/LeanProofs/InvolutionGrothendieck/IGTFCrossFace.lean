import LeanProofs.InvolutionGrothendieck.IGTFCrossLaw
import LeanProofs.InvolutionGrothendieck.IGTFOriented
import LeanProofs.InvolutionGrothendieck.IGFaceStep
import LeanProofs.InvolutionGrothendieck.IGPull

namespace IG
open IGF

theorem tf_cross_law {N J K t : ℕ} {v : Inv} {G : List Inv} (hv : v ∈ allInvs N) (hJ : J ≤ N) (hK : K ≤ N) (hvk : ev v J = K) (hL : CrossLaw N J K v G) : ThresholdFace N v G K t := by
  intro x hx ht
  obtain ⟨hxa, hdom, heq⟩ := mem_Kset.1 hx
  have eqf : ∀ r s, r ≤ N → s ≤ N → ¬ inD v J r s → ¬ inD v J s r → crk x r s = crk v r s := by
    intro r s hr hs h1 h2
    apply heq r s hr hs
    intro hm
    obtain ⟨g, hg, hne⟩ := (mem_Rset_iff hr hs).1 hm
    obtain ⟨i, hi, hcg⟩ := hL.2.1 g hg
    rcases (hcg.2.2 r s hr hs).1 hne with h | h
    · exact h1 ⟨i, hi, h.1, h.2.1, h.2.2.1, by rw [hvk]; exact h.2.2.2⟩
    · exact h2 ⟨i, hi, h.2.2.1, h.2.2.2, h.1, by rw [hvk]; exact h.2.1⟩
  rw [mem_Kset]
  refine ⟨hxa, hdom, ?_⟩
  intro p q hp hq hnot
  by_contra hne
  have hd := hdom p q hp hq
  have hlt : crk v p q < crk x p q := lt_of_le_of_ne hd (Ne.symm hne)
  have key : ∃ a, FreeRise v J a ∧ t < a ∧
      ((a ≤ p ∧ p < J ∧ ev v a ≤ q ∧ q < K) ∨ (ev v a ≤ p ∧ p < K ∧ a ≤ q ∧ q < J)) := by
    by_cases h1 : inD v J p q
    · obtain ⟨a, ha, hta, h2, h3, h4, h5⟩ := retained_cell hv hxa hJ hK hvk ht hL.1 hdom eqf h1 hlt
      exact ⟨a, ha, hta, Or.inl ⟨h2, h3, h4, h5⟩⟩
    · by_cases h2 : inD v J q p
      · have s1 := crk_symm hv p hp q hq
        have s2 := crk_symm hxa p hp q hq
        have hlt' : crk v q p < crk x q p := by omega
        obtain ⟨a, ha, hta, b2, b3, b4, b5⟩ := retained_cell hv hxa hJ hK hvk ht hL.1 hdom eqf h2 hlt'
        exact ⟨a, ha, hta, Or.inr ⟨b4, b5, b2, b3⟩⟩
      · exact False.elim (hne (eqf p q hp hq h1 h2))
  obtain ⟨a, ha, hta, hcase⟩ := key
  obtain ⟨g, hg, hcg⟩ := hL.2.2 a ha
  have hgK : ev g K = a := hcg.1
  have htg : t < ev g K := by omega
  have hmem : g ∈ FilterAt G K t := List.mem_filter.2 ⟨hg, decide_eq_true htg⟩
  have hdiff : crk g p q ≠ crk v p q := (hcg.2.2 p q hp hq).2 hcase
  exact hnot ((mem_Rset_iff hp hq).2 ⟨g, hmem, hdiff⟩)

#print axioms tf_cross_law
end IG
