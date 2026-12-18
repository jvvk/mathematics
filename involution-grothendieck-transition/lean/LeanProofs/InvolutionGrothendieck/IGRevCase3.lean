import LeanProofs.InvolutionGrothendieck.IGRevCase0
namespace IG
open IGF
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

theorem rev_case3 {N a b c d : ℕ} {v : Inv} (hv : v ∈ allInvs N)
    (h1 : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hN : d ≤ N)
    (ha : ev v a = b) (hb : ev v b = a) (hc : ev v c = d) (hd : ev v d = c) :
    revI N (tau v b c) = tau (revI N v) (N+1-c) (N+1-b) := by
  have ra : ev (revI N v) (N+1-a) = (N+1-b) := by rw [rev_val (by omega) (by omega),ha]
  have rb : ev (revI N v) (N+1-b) = (N+1-a) := by rw [rev_val (by omega) (by omega),hb]
  have rc : ev (revI N v) (N+1-c) = (N+1-d) := by rw [rev_val (by omega) (by omega),hc]
  have rd : ev (revI N v) (N+1-d) = (N+1-c) := by rw [rev_val (by omega) (by omega),hd]
  have s : ([b,c,a,d].dedup).insertionSort (· ≤ ·) = [a,b,c,d] := by
    simp [List.dedup_cons_of_mem,List.dedup_cons_of_notMem,List.insertionSort,List.orderedInsert,
      show a ≤ b by omega, show ¬ b ≤ a by omega, show a ≠ b by omega, show b ≠ a by omega,
      show a ≤ c by omega, show ¬ c ≤ a by omega, show a ≠ c by omega, show c ≠ a by omega,
      show a ≤ d by omega, show ¬ d ≤ a by omega, show a ≠ d by omega, show d ≠ a by omega,
      show b ≤ c by omega, show ¬ c ≤ b by omega, show b ≠ c by omega, show c ≠ b by omega,
      show b ≤ d by omega, show ¬ d ≤ b by omega, show b ≠ d by omega, show d ≠ b by omega,
      show c ≤ d by omega, show ¬ d ≤ c by omega, show c ≠ d by omega, show d ≠ c by omega]
  have t : ([(N+1-c),(N+1-b),(N+1-d),(N+1-a)].dedup).insertionSort (· ≤ ·) = [(N+1-d),(N+1-c),(N+1-b),(N+1-a)] := by
    simp [List.dedup_cons_of_mem,List.dedup_cons_of_notMem,List.insertionSort,List.orderedInsert,
      show (N+1-d) ≤ (N+1-c) by omega, show ¬ (N+1-c) ≤ (N+1-d) by omega, show (N+1-d) ≠ (N+1-c) by omega, show (N+1-c) ≠ (N+1-d) by omega,
      show (N+1-d) ≤ (N+1-b) by omega, show ¬ (N+1-b) ≤ (N+1-d) by omega, show (N+1-d) ≠ (N+1-b) by omega, show (N+1-b) ≠ (N+1-d) by omega,
      show (N+1-d) ≤ (N+1-a) by omega, show ¬ (N+1-a) ≤ (N+1-d) by omega, show (N+1-d) ≠ (N+1-a) by omega, show (N+1-a) ≠ (N+1-d) by omega,
      show (N+1-c) ≤ (N+1-b) by omega, show ¬ (N+1-b) ≤ (N+1-c) by omega, show (N+1-c) ≠ (N+1-b) by omega, show (N+1-b) ≠ (N+1-c) by omega,
      show (N+1-c) ≤ (N+1-a) by omega, show ¬ (N+1-a) ≤ (N+1-c) by omega, show (N+1-c) ≠ (N+1-a) by omega, show (N+1-a) ≠ (N+1-c) by omega,
      show (N+1-b) ≤ (N+1-a) by omega, show ¬ (N+1-a) ≤ (N+1-b) by omega, show (N+1-b) ≠ (N+1-a) by omega, show (N+1-a) ≠ (N+1-b) by omega]
  apply ev_ext (revI_mem (tau_mem hv (by omega) (by omega) (by omega)))
    (tau_mem (revI_mem hv) (by omega) (by omega) (by omega))
  intro i hi hni
  rw [ev_revI hi hni]
  unfold tau
  simp only [ha, hb, hc, hd, ra, rb, rc, rd,s,t]
  have hL := mem_allInvs_length hv
  have hR := mem_allInvs_length (revI_mem hv)
  simp [ha, hb, hc, hd, ra, rb, rc, rd,
      show a ≤ b by omega, show ¬ b ≤ a by omega, show a ≠ b by omega, show b ≠ a by omega,
      show a ≤ c by omega, show ¬ c ≤ a by omega, show a ≠ c by omega, show c ≠ a by omega,
      show a ≤ d by omega, show ¬ d ≤ a by omega, show a ≠ d by omega, show d ≠ a by omega,
      show b ≤ c by omega, show ¬ c ≤ b by omega, show b ≠ c by omega, show c ≠ b by omega,
      show b ≤ d by omega, show ¬ d ≤ b by omega, show b ≠ d by omega, show d ≠ b by omega,
      show c ≤ d by omega, show ¬ d ≤ c by omega, show c ≠ d by omega, show d ≠ c by omega,
      show (N+1-d) ≤ (N+1-c) by omega, show ¬ (N+1-c) ≤ (N+1-d) by omega, show (N+1-d) ≠ (N+1-c) by omega, show (N+1-c) ≠ (N+1-d) by omega,
      show (N+1-d) ≤ (N+1-b) by omega, show ¬ (N+1-b) ≤ (N+1-d) by omega, show (N+1-d) ≠ (N+1-b) by omega, show (N+1-b) ≠ (N+1-d) by omega,
      show (N+1-d) ≤ (N+1-a) by omega, show ¬ (N+1-a) ≤ (N+1-d) by omega, show (N+1-d) ≠ (N+1-a) by omega, show (N+1-a) ≠ (N+1-d) by omega,
      show (N+1-c) ≤ (N+1-b) by omega, show ¬ (N+1-b) ≤ (N+1-c) by omega, show (N+1-c) ≠ (N+1-b) by omega, show (N+1-b) ≠ (N+1-c) by omega,
      show (N+1-c) ≤ (N+1-a) by omega, show ¬ (N+1-a) ≤ (N+1-c) by omega, show (N+1-c) ≠ (N+1-a) by omega, show (N+1-a) ≠ (N+1-c) by omega,
      show (N+1-b) ≤ (N+1-a) by omega, show ¬ (N+1-a) ≤ (N+1-b) by omega, show (N+1-b) ≠ (N+1-a) by omega, show (N+1-a) ≠ (N+1-b) by omega]
  rw [ev_upd (by omega) (by omega),ev_upd (by omega) (by omega)]
  simp only [lk,ev_revI (y:=v) hi hni]
  split_ifs <;> simp <;> omega

#print axioms rev_case3
end IG
