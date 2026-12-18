import LeanProofs.InvolutionGrothendieck.IGMarkValue

namespace IG
open IGF

theorem arc_six {N i d k : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hi : 1 ≤ i) (hid : i < d)
    (hdk : d+1 < k) (hkn : k ≤ N) (hvi : ev v i = d+1) (hvd : ev v d = k) :
    ev (tau v i d) d = d+1 ∧ ev (tau v i d) (d+1) = d := by
  have hs : ([i, d, d+1, k].dedup) = [i, d, d+1, k] := by
    apply List.dedup_eq_self.2
    simp <;> omega
  have h1 : i ≤ d := by omega
  have h2 : i ≤ d+1 := by omega
  have h3 : i ≤ k := by omega
  have h4 : d ≤ d+1 := by omega
  have h5 : d ≤ k := by omega
  have h6 : d+1 ≤ k := by omega
  have hsort : List.insertionSort (· ≤ ·) [i, d, d+1, k] = [i, d, d+1, k] := by
    simp [List.insertionSort, List.orderedInsert, h1, h2, h3, h4, h5, h6]
  have ht : tau v i d = upd v [(i,k),(k,i),(d,d+1),(d+1,d)] := by
    unfold tau
    rw [hvi, hvd, hs, hsort]
    simp [hvi, hvd]
  rw [ht]
  constructor
  · exact mark_final hv (by omega) (by omega) (by simp [lk, show i ≠ d by omega, show k ≠ d by omega, show i ≠ d+1 by omega, show k ≠ d+1 by omega])
  · exact mark_final hv (by omega) (by omega) (by simp [lk, show i ≠ d by omega, show k ≠ d by omega, show i ≠ d+1 by omega, show k ≠ d+1 by omega])

end IG

#print axioms IG.arc_six
