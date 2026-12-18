import LeanProofs.InvolutionGrothendieck.IGInactive
open IGF
namespace IG

theorem push_k {N j k p q : ℕ} {v x : Inv} (D : FaceData N j k v x)
    (h : inD v j p q) (inc : crk v p q < crk x p q)
    (h0 : crk x j q = crk v j q) : ev x k ≤ p := by
  have hjk := D.hjk
  have hj := D.hj
  have hk := D.hk
  obtain ⟨a, ha, hap, hpj, hq0, hq⟩ := h
  have hqk : q < k := by rw [← D.hvk]; exact hq
  have hbd : crk x p k = crk v p k :=
    D.eq p k (by omega) D.hk
      (fun ⟨b, _, _, _, _, h5⟩ => by rw [D.hvk] at h5; omega)
      (fun ⟨b, _, h2, h3, _, _⟩ => by omega)
  exact forced_endpoint D.hv D.hx D.hj D.hk D.hvk ha hap hpj hq0 hqk inc
    (D.dom j (k-1) D.hj (by omega)) h0 hbd

theorem force_k {N j k p q : ℕ} {v x : Inv} (D : FaceData N j k v x)
    (h : inD v j p q) (inc : crk v p q < crk x p q) :
    ev x k ≤ p ∨ (ev x k ≤ q ∧ q < j) := by
  have hjk := D.hjk
  have hj := D.hj
  have hk := D.hk
  by_cases hp : ev x k ≤ p
  · exact Or.inl hp
  right
  have hne : crk x j q ≠ crk v j q := fun h0 => hp (push_k D h inc h0)
  obtain ⟨a, ha, hap, hpj, hq0, hq⟩ := id h
  have hqk : q < k := by rw [← D.hvk]; exact hq
  have hlt : crk v j q < crk x j q :=
    lt_of_le_of_ne (D.dom j q D.hj (by omega)) (Ne.symm hne)
  have hin : inD v j q j := by
    by_contra hn
    have := D.eq j q D.hj (by omega)
      (fun ⟨b, _, _, h3, _, _⟩ => by omega) hn
    exact hne this
  obtain ⟨b, _, _, hqj, _, _⟩ := id hin
  have s1 := crk_symm D.hv j D.hj q (by omega)
  have s2 := crk_symm D.hx j D.hj q (by omega)
  have inc' : crk v q j < crk x q j := by omega
  have h0' : crk x j j = crk v j j :=
    D.eq j j D.hj D.hj
      (fun ⟨b, _, _, h3, _, _⟩ => by omega)
      (fun ⟨b, _, _, h3, _, _⟩ => by omega)
  exact ⟨push_k D hin inc' h0', hqj⟩

end IG

#print axioms IG.force_k
