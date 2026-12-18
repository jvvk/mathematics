import LeanProofs.InvolutionGrothendieck.IGFullLocal
import LeanProofs.InvolutionGrothendieck.IGAdjWitness

namespace IG
open IGF

theorem keep_low {N j k b : ℕ} {v x : Inv} (hv : v ∈ allInvs N) (hx : x ∈ allInvs N) (hj : j ≤ N) (hjk : j < k) (hvk : ev v j = k) (hb : b < j) (hxj : b < ev x j)
    (dom : ∀ p q, p ≤ N → q ≤ N → crk v p q ≤ crk x p q)
    (side : ∀ a, 1 ≤ a → a ≤ b → (j < ev x a ↔ j < ev v a))
    (active : ∀ a, 1 ≤ a → a ≤ b → ev v a < j → ev x a ≠ ev v a → (∀ z, 1 ≤ z → z < a → ev v z < j → ev x z = ev v z) → FreeRise v j (ev v a))
    (bound : ∀ r, 1 ≤ r → r < j → ev x r ≠ ev v r → ev v r < k) :
    ∀ i, 1 ≤ i → i ≤ b → ev v i < j → ev x i = ev v i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h1 hib hvi
    by_contra hne
    have hiN : i ≤ N := by omega
    have hxi := ev_invol hx h1 hiN
    have hrange := ev_range hx h1 hiN
    have hs := side i h1 hib
    have hrj : ev x i < j := by
      have hle : ¬ j < ev x i := fun h => by have := hs.mp h; omega
      have hn : ev x i ≠ j := by
        intro h
        rw [h] at hxi
        omega
      omega
    have hrise := active i h1 hib hvi hne (fun z hz hzi hzj => ih z hzi hz (by omega) hzj)
    obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hrg := ev_range hx h1 hiN
    have hag : crk v i' (ev x i) = crk x i' (ev x i) :=
      crk_eq_of_agree i' (fun a ha1 ha2 => by
        by_cases h : ev v a < j
        · rw [ih a (by omega) ha1 (by omega) h]
        have hvne : ev v a ≠ j := by
          intro he
          have := ev_invol hv ha1 (by omega)
          rw [he,hvk] at this
          omega
        have := (side a ha1 (by omega)).2 (by omega)
        omega)
    have hlt : ev v i < ev x i := by
      by_contra hc
      have hc2 : ev x i < ev v i := by omega
      have h3 := dom i (ev x i) hiN hrg.2
      rw [hi'] at h3 hc2 hag
      rw [crk_succ, crk_succ] at h3
      have hx0 : ¬ (ev x (i'+1) < ev x (i'+1)) := lt_irrefl _
      rw [if_neg hx0, if_pos hc2] at h3
      omega
    have hxr : ev x (ev x i) = i := ev_invol hx h1 hiN
    have hvr : ev v (ev x i) ≠ i := by
      intro h
      have := ev_invol hv h1 hiN
      rw [← h] at hlt
      have h5 : ev v (ev v (ev x i)) = ev x i := ev_invol hv hrg.1 hrg.2
      rw [h] at h5
      omega
    have hch : ev x (ev x i) ≠ ev v (ev x i) := by
      rw [hxr]; exact fun h => hvr h.symm
    have hbound := bound _ hrg.1 hrj hch
    have hsr := ev_invol hv hrg.1 hrg.2
    have hsg := ev_range hv hrg.1 hrg.2
    rcases Nat.lt_or_gt_of_ne hvr with h | h
    · have h6 := ih (ev v (ev x i)) h hsg.1 (by omega) (by omega)
      rw [hsr] at h6
      have h7 := ev_invol hx hsg.1 hsg.2
      rw [h6] at h7
      omega
    · have hblk := hrise.2.2.2
      have hiv := ev_invol hv h1 hiN
      apply hblk (ev x i) hlt hrj
      rw [hiv, hvk]
      exact ⟨h,hbound⟩

#print axioms keep_low
end IG
