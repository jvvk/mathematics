import LeanProofs.InvolutionGrothendieck.IGLiftRow
import LeanProofs.InvolutionGrothendieck.IGLiftArith
import LeanProofs.InvolutionGrothendieck.IGCornerBound

namespace IG
open IGF

theorem lift_rank {N d : ℕ} (hd : 1 ≤ d) (hn : d < N) : ∀ w ∈ allInvs N, ∀ x ∈ allInvs N,
      ev w d < ev w (d+1) → ev x (d+1) < ev x d →
      (∀ p q, p ≤ N → q ≤ N → crk w p q ≤ crk x p q) →
      (∀ p q, p ≤ N → q ≤ N → crk (theta N d w) p q ≤ crk x p q) ∧
      (∀ p q, p ≤ N → q ≤ N → crk w p q ≤ crk (theta N d x) p q) := by
  intro w hw x hx ha hb hle
  have htw := theta_mem hw hd hn
  have htx := theta_mem hx hd hn
  have hdN : d ≤ N := hn.le
  have key : ∀ p q, p ≤ N → q ≤ N →
      crk (theta N d w) p q ≤ crk x p q ∧ crk w p q ≤ crk (theta N d x) p q := by
    intro p q hp hq
    by_cases hpd : p = d
    · by_cases hqd : q = d
      · rw [hpd, hqd]
        obtain ⟨A, B⟩ := lift_arith hw hx hd hn ha hb hle
        have t1 := (theta_corner_bounds hw hd hn).1 ha
        have t2 := (theta_corner_bounds hx hd hn).2 hb
        have c1 := corner_psi hx hd hn
        have c2 := corner_psi hw hd hn
        constructor <;> omega
      · rw [hpd]
        exact lift_row hw hx hd hn hqd ha hb (fun r hr => hle r q hr hq)
    · by_cases hqd : q = d
      · rw [hqd]
        have h := lift_row hw hx hd hn hpd ha hb (fun r hr => hle r p hr hp)
        have s1 := crk_symm htw p hp d hdN
        have s2 := crk_symm hx p hp d hdN
        have s3 := crk_symm hw p hp d hdN
        have s4 := crk_symm htx p hp d hdN
        obtain ⟨h1, h2⟩ := h
        constructor <;> omega
      · rw [crk_theta_off hw hd hn hp hq hpd hqd, crk_theta_off hx hd hn hp hq hpd hqd]
        exact ⟨hle p q hp hq, hle p q hp hq⟩
  exact ⟨fun p q hp hq => (key p q hp hq).1, fun p q hp hq => (key p q hp hq).2⟩

end IG

#print axioms IG.lift_rank
