import LeanProofs.InvolutionGrothendieck.IGRevRank
import LeanProofs.InvolutionGrothendieck.IGLowRank
namespace IG
open IGF

theorem rev_val {N : ℕ} {y : Inv} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ N) :
    ev (revI N y) (N+1-i) = N+1-ev y i := by
  rw [ev_revI (by omega) (by omega),Nat.sub_sub_self (by omega : i ≤ N+1)]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

theorem rev_case0 {N a b : ℕ} {v : Inv} (hv : v ∈ allInvs N)
    (h1 : 1 ≤ a) (hab : a < b) (hN : b ≤ N)
    (ha : ev v a = a) (hb : ev v b = b) :
    revI N (tau v a b) = tau (revI N v) (N+1-b) (N+1-a) := by
  have ra : ev (revI N v) (N+1-a) = (N+1-a) := by rw [rev_val (by omega) (by omega),ha]
  have rb : ev (revI N v) (N+1-b) = (N+1-b) := by rw [rev_val (by omega) (by omega),hb]
  have s : ([a,b,a,b].dedup).insertionSort (· ≤ ·) = [a,b] := by
    simp [List.dedup_cons_of_mem,List.dedup_cons_of_notMem,List.insertionSort,List.orderedInsert,
      show a ≤ b by omega, show ¬ b ≤ a by omega, show a ≠ b by omega, show b ≠ a by omega]
  have t : ([(N+1-b),(N+1-a),(N+1-b),(N+1-a)].dedup).insertionSort (· ≤ ·) = [(N+1-b),(N+1-a)] := by
    simp [List.dedup_cons_of_mem,List.dedup_cons_of_notMem,List.insertionSort,List.orderedInsert,
      show (N+1-b) ≤ (N+1-a) by omega, show ¬ (N+1-a) ≤ (N+1-b) by omega, show (N+1-b) ≠ (N+1-a) by omega, show (N+1-a) ≠ (N+1-b) by omega]
  apply ev_ext (revI_mem (tau_mem hv (by omega) (by omega) (by omega)))
    (tau_mem (revI_mem hv) (by omega) (by omega) (by omega))
  intro i hi hni
  rw [ev_revI hi hni]
  unfold tau
  simp only [ha, hb, ra, rb,s,t]
  have hL := mem_allInvs_length hv
  have hR := mem_allInvs_length (revI_mem hv)
  simp [ha, hb, ra, rb,
      show a ≤ b by omega, show ¬ b ≤ a by omega, show a ≠ b by omega, show b ≠ a by omega,
      show (N+1-b) ≤ (N+1-a) by omega, show ¬ (N+1-a) ≤ (N+1-b) by omega, show (N+1-b) ≠ (N+1-a) by omega, show (N+1-a) ≠ (N+1-b) by omega]
  rw [ev_upd (by omega) (by omega),ev_upd (by omega) (by omega)]
  simp only [lk,ev_revI (y:=v) hi hni]
  split_ifs <;> simp <;> omega

#print axioms rev_case0
end IG
