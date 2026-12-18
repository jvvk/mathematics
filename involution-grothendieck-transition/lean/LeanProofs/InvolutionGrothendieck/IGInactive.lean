import LeanProofs.InvolutionGrothendieck.IGFaceData

namespace IG
open IGF

theorem fd_bound {N j k a : ℕ} {v x : Inv} (D : FaceData N j k v x)
    (h1 : 1 ≤ a) (ha : a < j) (hd : ev x a ≠ ev v a) : ev v a < k := by
  have hjN := D.hj
  have hjk := D.hjk
  have haN : a ≤ N := by omega
  rcases whole_local D.hv D.hx D.hj1 D.hj D.hvk D.eq h1 haN (by omega) (by omega) hd with h | h
  · have := h.2.2.1
    rw [D.hvk] at this
    exact this
  · have h2 := h.2.1
    omega

theorem fd_inverse {N j k a : ℕ} {v x : Inv} (D : FaceData N j k v x)
    (h1 : 1 ≤ a) (ha : a < j) (hd : ev x a ≠ ev v a) :
    ev x (ev v a) ≠ ev v (ev v a) := by
  have hjN := D.hj
  have haN : a ≤ N := by omega
  intro h
  obtain ⟨c1, c2⟩ := ev_range D.hv h1 haN
  rw [ev_invol D.hv h1 haN] at h
  have h3 := ev_invol D.hx c1 c2
  rw [h] at h3
  exact hd h3

theorem fd_inactive {N j k a : ℕ} {v x : Inv} (D : FaceData N j k v x)
    (h1 : 1 ≤ a) (ha : a < j) (hd : ev x a ≠ ev v a)
    (hn : ¬FreeRise v j a) :
    FreeRise v j (ev v a) ∧ a < ev v a ∧ ev x a ≤ j ∧ ev x j ≤ a := by
  have hjN := D.hj
  have hjk := D.hjk
  have haN : a ≤ N := by omega
  have hc : FreeRise v j (ev v a) := by
    rcases whole_local D.hv D.hx D.hj1 D.hj D.hvk D.eq h1 haN (by omega) (by omega) hd with h | h
    · exact absurd h hn
    · exact h
  obtain ⟨s, has, hsj, hjs, hsk⟩ := high_block D.hv D.hj D.hvk D.hjk h1 ha hc hn
  have hcj : ev v a < j := hc.2.1
  have hinv := ev_invol D.hv h1 haN
  have hlt : a < ev v a := by
    by_contra hh
    have hb : ¬ FreeRise v j (ev v a) :=
      blocked_low D.hvk (s := s) (a := ev v a) (by omega) hsj
        hjs hsk (by omega)
    exact hb hc
  have side := high_side D.hv D.hj D.hjk D.hvk has hsj hjs hsk D.eq
  refine ⟨hc,hlt,le_of_not_gt (fun h => (not_lt_of_ge hcj.le) ((side a h1 le_rfl).mp h)),?_⟩
  by_contra! hxj
  apply hd
  apply keep_low D.hv D.hx D.hj D.hjk D.hvk ha hxj D.dom side _ (fun _ => fd_bound D) a h1 le_rfl hcj
  intro z hz hza hzj hch _
  exact (whole_local D.hv D.hx D.hj1 D.hj D.hvk D.eq hz (by omega) (by omega) (by omega) hch).resolve_left
    (blocked_low D.hvk (by omega) hsj hjs hsk hzj)

#print axioms fd_inactive
end IG
