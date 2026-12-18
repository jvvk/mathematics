import LeanProofs.InvolutionGrothendieck.IGMove
import LeanProofs.InvolutionGrothendieck.IGSelectRows

namespace IG
open IGF

theorem move_of {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N)
    (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k))
    (hvd : ev v (d+1) < ev v d) : Move N d j k v (theta N d v) ∧ susL N d v ≠ v := by
  obtain ⟨hnN, hv, hfix, hj1, hjk, hkn, hvj⟩ := hA
  have hvk : ev v k = j := adm_ev_k (n:=n) (N:=N) ⟨hnN, hv, hfix, hj1, hjk, hkn, hvj⟩
  have hevd : ev v d = k ∨ ev v d = j := by
    rcases hm with h | h
    · left; rw [← h]; exact hvj
    · right; rw [← h]; exact hvk
  have h1 : ev v d ≠ d + 1 := by
    rcases hevd with h | h
    · rw [h]; exact he.2
    · rw [h]; exact he.1
  have h2 : ev v d = d → ev v (d+1) ≠ d + 1 := by
    intro h; omega
  have hne : v ≠ susL N d v := ne_susL_of_cases hv hd hn h1 h2
  have hne' : susL N d v ≠ v := Ne.symm hne
  have hth : theta N d v = susL N d v := theta_eq_of_ne hne'
  have hbi : ev v (ev v (d+1)) = d+1 := ev_invol hv (by omega) (by omega)
  refine ⟨?_, hne'⟩
  exact
  { hv := hv
    hd := hd
    hn := hn
    hj := hj1
    hjk := hjk
    hk := by omega
    hm := hm
    he := he
    hvj := hvj
    hvk := hvk
    hwj := hW.2.2.2.2.2.2
    desc := hvd
    hwd := by rw [hth]; exact (ev_susL_d hd hn).1
    low := by
      intro i hi1 hid
      rw [hth, ev_susL (by omega) (by omega)]
      have : sv d i = i := by
        unfold sv
        rw [if_neg (by omega), if_neg (by omega)]
      rw [this]
    nd := by
      intro i hi1 hij h
      have := ev_invol (N := N) hv hi1 (by omega)
      rw [h] at this
      rcases hm with hm | hm <;> rcases hevd with he' | he' <;> omega
    hbi := hbi
    hb := (ev_range hv (a:=d+1) (by omega) hn).1
    hbd := by
      intro h
      rw [h] at hbi
      exact h1 hbi }

#print axioms move_of

end IG
