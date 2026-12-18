import LeanProofs.InvolutionGrothendieck.IGRect
import LeanProofs.InvolutionGrothendieck.IGAdjWitness

namespace IG
open IGF

theorem tf_low {N j t : ℕ} {v x : Inv} (hv : v ∈ allInvs N) (hx : x ∈ allInvs N)
    (hj : j ≤ N) (ht : t < j) (hfix : ev v j = j) (htx : t < ev x j)
    (hdom : ∀ p q, p ≤ N → q ≤ N → crk v p q ≤ crk x p q)
    (hloc : ∀ a, 1 ≤ a → a ≤ N → a ≠ j → ev x a ≠ ev v a → FreeRise v j a) :
    ∀ i, 1 ≤ i → i ≤ t → ev x i = ev v i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro h1 hit
    by_contra hne
    have hiN : i ≤ N := by omega
    have hij : i ≠ j := by omega
    have hrise := hloc i h1 hiN hij hne
    obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hrg := ev_range hx h1 hiN
    have hag : crk v i' (ev x i) = crk x i' (ev x i) :=
      crk_eq_of_agree i' (fun a ha1 ha2 => by
        rw [IH a (by omega) ha1 (by omega)])
    have hlt : ev v i < ev x i := by
      by_contra hc
      have hc2 : ev x i < ev v i := by omega
      have h3 := hdom i (ev x i) hiN hrg.2
      rw [hi'] at h3 hc2 hag
      rw [crk_succ, crk_succ] at h3
      have hx0 : ¬ (ev x (i'+1) < ev x (i'+1)) := lt_irrefl _
      rw [if_neg hx0, if_pos hc2] at h3
      omega
    have hxr : ev x (ev x i) = i := ev_invol hx h1 hiN
    have hrj : ev x i ≠ j := by
      intro h
      rw [h] at hxr
      omega
    have hvr : ev v (ev x i) ≠ i := by
      intro h
      have := ev_invol hv h1 hiN
      rw [← h] at hlt
      have h5 : ev v (ev v (ev x i)) = ev x i := ev_invol hv hrg.1 hrg.2
      rw [h] at h5
      omega
    have hch : ev x (ev x i) ≠ ev v (ev x i) := by
      rw [hxr]; exact fun h => hvr h.symm
    have hfr := hloc (ev x i) hrg.1 hrg.2 hrj hch
    obtain ⟨_, hrlt, hvrj, _⟩ := hfr
    rw [hfix] at hvrj
    have hsr := ev_invol hv hrg.1 hrg.2
    have hsg := ev_range hv hrg.1 hrg.2
    rcases Nat.lt_or_gt_of_ne hvr with hs | hs
    · have h6 := IH (ev v (ev x i)) hs hsg.1 (by omega)
      rw [hsr] at h6
      have h7 := ev_invol hx hsg.1 hsg.2
      rw [h6] at h7
      omega
    · obtain ⟨_, _, _, hblk⟩ := hrise
      apply hblk (ev v (ev x i)) hs (by omega)
      rw [hsr, hfix]
      exact ⟨hlt, hrlt⟩

#print axioms tf_low

end IG
