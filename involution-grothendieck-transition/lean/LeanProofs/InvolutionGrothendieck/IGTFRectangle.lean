import LeanProofs.InvolutionGrothendieck.IGRect
import LeanProofs.InvolutionGrothendieck.IGSym

namespace IG
open IGF

theorem forced_endpoint {N J K i p q : ℕ} {v x : Inv} (hv : v ∈ allInvs N) (hx : x ∈ allInvs N) (hJ : J ≤ N) (hK : K ≤ N) (hvk : ev v J = K) (ha : FreeRise v J i) (hip : i ≤ p) (hp : p < J) (hq0 : ev v i ≤ q) (hq : q < K) (hinc : crk v p q < crk x p q) (hdom : crk v J (K-1) ≤ crk x J (K-1)) (hz : crk x J q = crk v J q) (hbd : crk x p K = crk v p K) : ev x K ≤ p := by
  by_contra hcon
  have hlt : p < ev x K := by omega
  obtain ⟨h1, h2, h3, h4⟩ := ha
  have hpN : p ≤ N := by omega
  have hevK : ev v K = J := by
    rw [← hvk]
    exact ev_invol hv (by omega) hJ
  have e : K - 1 + 1 = K := by omega
  have c1 := col_step hx p hpN (K-1) (by omega)
  have c2 := col_step hv p hpN (K-1) (by omega)
  rw [e] at c1 c2
  have n1 : ¬ ev x K ≤ p := by omega
  have n2 : ¬ ev v K ≤ p := by omega
  rw [if_neg n1] at c1
  rw [if_neg n2] at c2
  have hz1 : crk x p (K-1) = crk v p (K-1) := by omega
  have hr : rectCnt v p J q (K-1) = 0 := by
    unfold rectCnt
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_Ico] at hs
    rw [if_neg]
    intro hc
    by_cases hsJ : s + 1 = J
    · rw [hsJ, hvk] at hc
      omega
    · have := h4 (s+1) (by omega) (by omega)
      apply this
      omega
  have := rect_zero_corners v x (by omega : p ≤ J) (by omega : q ≤ K-1) hr hinc.le hdom hz1 hz
  omega

#print axioms forced_endpoint

end IG
