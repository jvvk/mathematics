import LeanProofs.InvolutionGrothendieck.IGWindows
open IGF
namespace IG

theorem surv_gap {N d j k q : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hd : 1 ≤ d) (hn : d < N)
    (hjk : j ≤ k) (hk : k ≤ N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1)
    (hvj : ev v j = k) (hnot : ¬SurvRegion v d j k d q)
    (hplus : SurvRegion v d j k (d+1) q) (hminus : SurvRegion v d j k (d-1) q) : False := by
  obtain ⟨r, hsr, hw⟩ := hplus
  obtain ⟨i, hsi, hwi⟩ := hminus
  have hjd : j = d ∧ d+1 < k ∧ ev v r ≤ d+1 ∧ r ≤ q ∧ q < j := by
    rcases hw with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exfalso; omega
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨hjd, hk2, hre, hrq, hqj⟩ := hjd
  have hfr := hsr.1
  have hr1 : 1 ≤ r := hfr.1
  have hrj : r < j := hfr.2.1
  have hrN : r ≤ N := by omega
  have hbr : ev v (d+1) < ev v r := hsr.2.1 hjd
  have hre' : ev v r = d+1 := by
    by_contra hne
    exact hnot ⟨r, hsr, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
  have hrb : r = ev v (d+1) := by
    have := ev_invol hv hr1 hrN
    rwa [hre',eq_comm] at this
  have hi := hsi.1
  have hi1 := hi.1
  have hij := hi.2.1
  have hci := hsi.2.1 hjd
  unfold Window at hwi
  have hvi : ev v i ≤ q := by
    by_contra hh
    exact hnot ⟨i,hsi, Or.inr ⟨by omega,by omega,by omega,by omega⟩⟩
  have hqi : q < i := by
    by_contra hh
    exact hnot ⟨i,hsi, Or.inr ⟨by omega,by omega,by omega,by omega⟩⟩
  have hinv := ev_invol hv hi1 (by omega : i ≤ N)
  have hc1 := (ev_range hv hi1 (by omega : i ≤ N)).1
  have hf : FreeRise v j (ev v i) := by
    by_contra hna
    obtain ⟨s, hcs, hsj, hjs, hsk⟩ := high_block hv (by omega) hvj (by omega) hc1
      (by omega) (by rw [hinv]; exact hi) hna
    have hne : ev v s ≠ d+1 := by
      intro h
      have := ev_invol hv (by omega : 1 ≤ s) (by omega)
      rw [h] at this
      omega
    exact hfr.2.2.2 s (by omega) hsj ⟨by omega,by omega⟩
  exact hnot ⟨ev v i,⟨hf,fun _ => by omega,fun _ => by omega⟩,
    Or.inr ⟨by omega,by omega,by omega,by omega⟩⟩
#print axioms surv_gap
end IG
