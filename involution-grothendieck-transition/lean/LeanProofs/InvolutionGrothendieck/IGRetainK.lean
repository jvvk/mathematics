import LeanProofs.InvolutionGrothendieck.IGForceK

namespace IG
open IGF

theorem retain_k {N j k p q : ℕ} {v x : Inv} (D : FaceData N j k v x)
    (h : inD v j p q) (inc : crk v p q < crk x p q) {t : ℕ} (ht : t < ev x k) :
    ∃ a, FreeRise v j a ∧ t < a ∧
      ((a ≤ p ∧ p < j ∧ ev v a ≤ q ∧ q < k) ∨
       (ev v a ≤ p ∧ p < k ∧ a ≤ q ∧ q < j)) := by
  have hf := force_k D h inc
  obtain ⟨i, hfi, hip, hpj, hiq, hqk⟩ := h
  have hqk' : q < k := by rw [← D.hvk]; exact hqk
  by_cases hit : t < i
  · exact ⟨i, hfi, hit, Or.inl ⟨hip, hpj, hiq, hqk'⟩⟩
  push_neg at hit
  have hxa : ev x (ev x k) = k := ev_invol D.hx (by have := D.hj1; have := D.hjk; omega) D.hk
  generalize ev x k = a at *
  have hjk := D.hjk
  have hj1 := D.hj1
  have hjN := D.hj
  have hap : a < j := by
    rcases hf with h1 | h1
    · omega
    · omega
  have ha1 : 1 ≤ a := by omega
  have haN : a ≤ N := by omega
  have hne : ev x a ≠ ev v a := by
    intro he
    rw [hxa] at he
    have h1 := ev_invol D.hv ha1 haN
    have h2 := ev_invol D.hv D.hj1 D.hj
    have h3 : ev v (ev v a) = ev v (ev v j) := by rw [← he, D.hvk]
    omega
  have hfa : FreeRise v j a := by
    by_contra hn
    have := (fd_inactive D ha1 hap hne hn).2.2.1
    rw [hxa] at this
    omega
  have hva : ev v a < k := by
    have := hfa.2.2.1
    rwa [D.hvk] at this
  have hac : ev v a ≤ ev v i := by
    by_contra hc
    push_neg at hc
    exact hfi.2.2.2 a (by omega) hap ⟨hc, by rw [D.hvk]; exact hva⟩
  have hi1 := hfi.1
  have hiN : i ≤ N := by omega
  have hr := ev_range D.hv hi1 hiN
  have hinv := ev_invol D.hv hi1 hiN
  rcases hf with h1 | h1
  · exact ⟨a, hfa, ht, Or.inl ⟨h1, hpj, by omega, hqk'⟩⟩
  · obtain ⟨haq, hqj⟩ := h1
    by_cases hca : a ≤ ev v i
    · have hcfr : FreeRise v j (ev v i) := by
        by_contra hn
        obtain ⟨s, hs1, hs2, hs3, hs4⟩ :=
          high_block D.hv D.hj D.hvk D.hjk (i := ev v i) (by omega) (by omega)
            (by rw [hinv]; exact hfi) hn
        exact blocked_low D.hvk (a := i) (by omega) hs2 hs3 hs4 (by omega) hfi
      exact ⟨ev v i, hcfr, by omega, Or.inr ⟨by rw [hinv]; omega, by omega, hiq, hqj⟩⟩
    · have hinva := ev_invol D.hv ha1 haN
      have hra := ev_range D.hv ha1 haN
      refine ⟨a, hfa, ht, Or.inr ⟨?_, by omega, haq, hqj⟩⟩
      by_contra hb
      push_neg at hb
      exact hfi.2.2.2 (ev v a) (by omega) (by omega)
        ⟨by rw [hinva]; omega, by rw [hinva, D.hvk]; omega⟩

#print axioms retain_k

end IG
