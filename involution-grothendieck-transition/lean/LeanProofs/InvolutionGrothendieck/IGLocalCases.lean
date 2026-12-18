import Mathlib
import LeanProofs.InvolutionGrothendieck.IGKSet

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem local_two_fixed {N : ℕ} {x y z : Inv}
    (hx : x ∈ allInvs N) (hy : y ∈ allInvs N) (hz : z ∈ allInvs N)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ N)
    (hya : ev y a = a) (hyb : ev y b = b)
    (hza : ev z a = b) (hzb : ev z b = a)
    (hxy : ∀ i, 1 ≤ i → i ≤ N → i ≠ a → i ≠ b → ev x i = ev y i)
    (hzy : ∀ i, 1 ≤ i → i ≤ N → i ≠ a → i ≠ b → ev z i = ev y i) :
    x = y ∨ x = z := by
  have ha2 : a ≤ N := by omega
  have hb1 : 1 ≤ b := by omega
  have hcr := ev_range hx ha ha2
  have hxa := ev_invol hx ha ha2
  have hxb := ev_invol hx hb1 hb
  by_cases c1 : ev x a = b
  · right
    apply inv_ext hx hz
    intro i i1 i2
    by_cases h1 : i = a
    · rw [h1, c1, hza]
    by_cases h2 : i = b
    · rw [h2, hzb]
      have := hxa
      rw [c1] at this
      exact this
    rw [hxy i i1 i2 h1 h2, hzy i i1 i2 h1 h2]
  by_cases c2 : ev x a = a
  · by_cases d1 : ev x b = b
    · left
      apply inv_ext hx hy
      intro i i1 i2
      by_cases h1 : i = a
      · rw [h1, c2, hya]
      by_cases h2 : i = b
      · rw [h2, d1, hyb]
      exact hxy i i1 i2 h1 h2
    · exfalso
      have er := ev_range hx hb1 hb
      have hea : ev x b ≠ a := fun h => by
        have := ev_inj hx ha ha2 hb1 hb (by omega)
        omega
      have h1 := hxy (ev x b) er.1 er.2 hea d1
      have h6 : ev y (ev x b) = b := by rw [← h1]; exact hxb
      have h5 := ev_invol hy er.1 er.2
      rw [h6, hyb] at h5
      omega
  · exfalso
    have h1 := hxy (ev x a) hcr.1 hcr.2 c2 c1
    have h2 : ev y (ev x a) = a := by rw [← h1]; exact hxa
    have h3 := ev_invol hy hcr.1 hcr.2
    rw [h2, hya] at h3
    omega

theorem local_three {N : ℕ} {x y z : Inv}
    (hx : x ∈ allInvs N) (hy : y ∈ allInvs N) (hz : z ∈ allInvs N)
    {a b d : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbd : b < d) (hd : d ≤ N)
    (hya : ev y a = b) (hyb : ev y b = a) (hyd : ev y d = d)
    (hza : ev z a = d) (hzb : ev z b = b) (hzd : ev z d = a)
    (hxy : ∀ i, 1 ≤ i → i ≤ N → i ≠ a → i ≠ b → i ≠ d → ev x i = ev y i)
    (hzy : ∀ i, 1 ≤ i → i ≤ N → i ≠ a → i ≠ b → i ≠ d → ev z i = ev y i)
    (hge : b ≤ ev x a) :
    x = y ∨ x = z := by
  have ha2 : a ≤ N := by omega
  have hb1 : 1 ≤ b := by omega
  have hb2 : b ≤ N := by omega
  have hd1 : 1 ≤ d := by omega
  have hcr := ev_range hx ha ha2
  have hxa := ev_invol hx ha ha2
  have hxb := ev_invol hx hb1 hb2
  have hxd := ev_invol hx hd1 hd
  have hc : ev x a = b ∨ ev x a = d := by
    by_contra h
    push_neg at h
    have h1 := hxy (ev x a) hcr.1 hcr.2 (by omega) h.1 h.2
    have h2 : ev y (ev x a) = a := by rw [← h1]; exact hxa
    have h3 := ev_invol hy hcr.1 hcr.2
    rw [h2, hya] at h3
    omega
  rcases hc with c1 | c1
  · left
    have hxb' : ev x b = a := by
      have := hxa
      rw [c1] at this
      exact this
    have er := ev_range hx hd1 hd
    have e1 : ev x d ≠ a := fun h => by
      rw [h] at hxd
      omega
    have e2 : ev x d ≠ b := fun h => by
      rw [h] at hxd
      omega
    have e3 : ev x d = d := by
      by_contra h
      have h1 := hxy (ev x d) er.1 er.2 e1 e2 h
      have h2 : ev y (ev x d) = d := by rw [← h1]; exact hxd
      have h3 := ev_invol hy er.1 er.2
      rw [h2, hyd] at h3
      omega
    apply inv_ext hx hy
    intro i i1 i2
    by_cases h1 : i = a
    · rw [h1, c1, hya]
    by_cases h2 : i = b
    · rw [h2, hxb', hyb]
    by_cases h3 : i = d
    · rw [h3, e3, hyd]
    exact hxy i i1 i2 h1 h2 h3
  · right
    have hxd' : ev x d = a := by
      have := hxa
      rw [c1] at this
      exact this
    have er := ev_range hx hb1 hb2
    have e1 : ev x b ≠ a := fun h => by
      rw [h] at hxb
      omega
    have e2 : ev x b ≠ d := fun h => by
      rw [h] at hxb
      omega
    have e3 : ev x b = b := by
      by_contra h
      have h1 := hxy (ev x b) er.1 er.2 e1 h e2
      have h2 : ev y (ev x b) = b := by rw [← h1]; exact hxb
      have h3 := ev_invol hy er.1 er.2
      rw [h2, hyb] at h3
      omega
    apply inv_ext hx hz
    intro i i1 i2
    by_cases h1 : i = a
    · rw [h1, c1, hza]
    by_cases h2 : i = b
    · rw [h2, e3, hzb]
    by_cases h3 : i = d
    · rw [h3, hxd', hzd]
    rw [hxy i i1 i2 h1 h2 h3, hzy i i1 i2 h1 h2 h3]

#print axioms local_two_fixed
#print axioms local_three

end IG
