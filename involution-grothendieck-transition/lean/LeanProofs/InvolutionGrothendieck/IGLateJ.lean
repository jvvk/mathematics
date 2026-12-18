import LeanProofs.InvolutionGrothendieck.IGLateLow

namespace IG
open IGF

theorem late_j {N j k p q t : ℕ} {v x : Inv} (D : FaceData N j k v x)
    (hp : p < j) (hq : q < k) (hinc : crk v p q < crk x p q)
    (htx : t < ev x j) (ht : j ≤ t) : Retained v j k p q t := by
  have hN := D.hk
  have hjN := D.hj
  have hvk := D.hvk
  have hjk := D.hjk
  obtain ⟨i, hi1, hip, hiq, hqx⟩ := crk_change hinc
  have hiN : i ≤ N := by omega
  have hxj : j < ev x j := by omega
  have hne : ev x i ≠ ev v i := by omega
  have hlt : i < j := by omega
  have hc : j < ev v i := fd_late D hi1 hlt hne hxj
  have hfr : FreeRise v j i := by
    rcases whole_local D.hv D.hx D.hj1 D.hj D.hvk D.eq hi1 hiN (by omega) (by omega) hne with h | h
    · exact h
    · exact absurd h.2.1 (by omega)
  by_cases hct : t < ev v i
  · exact ⟨i, hfr, by unfold markJ; rw [if_pos (Or.inr hc)]; exact hct,
      Or.inl ⟨hip, hp, hiq, hq⟩⟩
  · push_neg at hct
    have hqN : q ≤ N := by omega
    have hpN : p ≤ N := by omega
    have hfk : FreeRise v k (ev v i) := free_transpose D.hv D.hj D.hvk hfr
    have hkj : ev v k = j := by
      rw [← D.hvk]; exact ev_invol D.hv D.hj1 D.hj
    have s1 := crk_symm D.hv p hpN q hqN
    have s2 := crk_symm D.hx p hpN q hqN
    have hinc' : crk v q p < crk x q p := by omega
    have hdom := D.dom k (j-1) hN (by omega)
    have hz : crk x k p = crk v k p :=
      D.eq k p hN hpN (by rintro ⟨a, _, _, h, _, _⟩; omega)
        (by rintro ⟨a, _, _, _, _, h⟩; omega)
    have hbd := late_clean D.hv D.hx D.hj1 D.hj D.hjk D.hk D.hvk hxj D.dom D.eq q hqN
    have hr : ev x j ≤ q :=
      forced_endpoint (J:=k) (K:=j) (i:=ev v i) (p:=q) (q:=p) D.hv D.hx D.hk D.hj hkj hfk
        (by omega) hq (by rw [ev_invol D.hv hi1 hiN]; exact hip) hp hinc' hdom hz hbd
    have hrN : ev x j ≤ N := by omega
    have hxr : ev x (ev x j) = j := ev_invol D.hx D.hj1 D.hj
    have hvr : ev v (ev x j) ≠ j := by
      intro h
      have := ev_invol D.hv (by omega : 1 ≤ ev x j) hrN
      rw [h, D.hvk] at this
      omega
    rcases whole_local D.hv D.hx D.hj1 D.hj D.hvk D.eq (a:=ev x j) (by omega) hrN
      (by omega) (by omega) (by rw [hxr]; exact fun h => hvr h.symm) with h | h
    · exact absurd h.2.1 (by omega)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have hva : ev v (ev v (ev x j)) = ev x j := ev_invol D.hv (by omega) hrN
      have hap : ev v (ev x j) ≤ p := by
        by_contra hn
        push_neg at hn
        exact hfr.2.2.2 _ (by omega) h2
          ⟨by omega, by omega⟩
      refine ⟨_, ⟨h1,h2,h3,h4⟩, ?_, Or.inl ⟨hap,hp,by omega,hq⟩⟩
      unfold markJ
      rw [hva, if_pos (Or.inr hxj)]
      exact htx

#print axioms late_j
end IG
