import LeanProofs.InvolutionGrothendieck.IGMarkValue

namespace IG
open IGF

theorem arc_six_general {N i d c k : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hi : 1 ≤ i) (hid : i < d)
    (hdc : d < c) (hdk : c < k) (hkn : k ≤ N) (hvi : ev v i = c) (hvd : ev v d = k) :
    ev (tau v i d) d = c ∧ ev (tau v i d) (c) = d := by
  have hs : ([i, d, c, k].dedup) = [i, d, c, k] := by
    apply List.dedup_eq_self.2
    simp <;> omega
  have h1 : i ≤ d := by omega
  have h2 : i ≤ c := by omega
  have h3 : i ≤ k := by omega
  have h4 : d ≤ c := by omega
  have h5 : d ≤ k := by omega
  have h6 : c ≤ k := by omega
  have hsort : List.insertionSort (· ≤ ·) [i, d, c, k] = [i, d, c, k] := by
    simp [List.insertionSort, h1, h4, h6]
  have ht : tau v i d = upd v [(i,k),(k,i),(d,c),(c,d)] := by
    unfold tau
    rw [hvi, hvd, hs, hsort]
    simp [hvi, hvd, show c ≠ d by omega]
  rw [ht]
  constructor
  · exact mark_final hv (by omega) (by omega) (by simp [lk, show i ≠ d by omega, show k ≠ d by omega, show i ≠ c by omega, show k ≠ c by omega, show d ≠ c by omega])
  · exact mark_final hv (by omega) (by omega) (by simp [lk, show i ≠ d by omega, show k ≠ d by omega, show i ≠ c by omega, show k ≠ c by omega, show d ≠ c by omega])

end IG

#print axioms IG.arc_six_general
