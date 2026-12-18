import LeanProofs.InvolutionGrothendieck.IGMove

open IGF

namespace IG

theorem move_start {N d j k : ℕ} {v w : Inv} (D : Move N d j k v w) {i : ℕ}
    (hf : FreeRise w (sv d j) i) (hne : i ≠ d)
    (hnb : k = d → i ≠ ev v (d+1)) : i < j ∧ (k = d → ev v (d+1) < i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  obtain ⟨he1, he2⟩ := D.he
  have hij : i < j := by
    unfold sv at h2
    split_ifs at h2 <;> omega
  refine ⟨hij, fun hk => ?_⟩
  have hib := hnb hk
  by_contra hlt
  have hlt' : i < ev v (d+1) := by omega
  have hj' : ev v d = j := by
    have := D.hvk
    rwa [hk] at this
  have hbj : ev v (d+1) < j := by
    have := D.desc
    omega
  have hjd : j ≤ d := by
    have := D.hjk
    omega
  have hn := D.hn
  have hid : i < d := by omega
  have hinv : ev v i ≠ d + 1 := by
    intro h
    have := ev_invol D.hv h1 (by omega : i ≤ N)
    rw [h] at this
    exact hib this.symm
  have hwi : ev w i = sv d (ev v i) := D.low i h1 hid
  have hne' : ev w i ≠ d := by
    rw [hwi]
    unfold sv
    split_ifs <;> omega
  have hwb : ev w (ev v (d+1)) = d := by
    rw [D.low _ D.hb (by omega), D.hbi]
    simp [sv]
  have hwj : ev w (sv d j) = d + 1 := by
    rw [D.hwj, hk]
    simp [sv]
  have hsv : j ≤ sv d j := by
    unfold sv
    split_ifs <;> omega
  have hlt1 : ev w i < d + 1 := by
    rw [hwj] at h3
    exact h3
  exact h4 (ev v (d+1)) hlt' (by omega)
    ⟨by rw [hwb]; omega, by rw [hwb, hwj]; omega⟩

theorem move_b {N d j k : ℕ} {v w : Inv} (D : Move N d j k v w) (h : k = d) :
    FreeRise w (sv d j) (ev v (d+1)) ∧ ev w (ev v (d+1)) = d := by
  have hj' : ev v d = j := by
    have := D.hvk
    rwa [h] at this
  have hbj : ev v (d+1) < j := by
    have := D.desc
    omega
  have hjd : j ≤ d := by
    have := D.hjk
    omega
  have hwb : ev w (ev v (d+1)) = d := by
    rw [D.low _ D.hb (by omega), D.hbi]
    simp [sv]
  have hwj : ev w (sv d j) = d + 1 := by
    rw [D.hwj, h]
    simp [sv]
  have hsv : j ≤ sv d j := by
    unfold sv
    split_ifs <;> omega
  refine ⟨⟨D.hb, by omega, by rw [hwb, hwj]; omega, ?_⟩, hwb⟩
  intro s _ _
  rw [hwb, hwj]
  omega

end IG

#print axioms IG.move_start
#print axioms IG.move_b
