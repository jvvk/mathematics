import LeanProofs.InvolutionGrothendieck.IGRevImage
import LeanProofs.InvolutionGrothendieck.IGMirrorTD

namespace IG
open IGF

theorem adj_plus_all {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d+1 ∨ k = d+1) (he : j ≠ d ∧ k ≠ d) (hW : Admissible n N (theta N d v) (sv d j) (sv d k)) (hvd : ev v (d+1) < ev v d) (hF : FreeLaw N) : StepTDb N d (KpFin N v k) (KpFin N (theta N d v) (sv d k)) := by
  obtain ⟨hnN, hv, _, hj1, hjk, hkn, _⟩ := hA
  have hA : Admissible n N v j k := ⟨hnN, hv, ‹_›, hj1, hjk, hkn, ‹_›⟩
  have E : N - (N - d) = d := by omega
  have hd1 : 1 ≤ N - d := by omega
  have hd2 : N - d < N := by omega
  have hde : d + (N - d) = N := by omega
  have hA' := rev_mark hA
  have hW' : ClosedMark N N (theta N (N-d) (revI N v)) (sv (N-d) (N+1-k)) (sv (N-d) (N+1-j)) := by
    rw [theta_rev hv hd hn, sv_rev hde (by omega) (by omega), sv_rev hde (by omega) (by omega)]
    exact rev_mark hW
  have hvd' : ev (revI N v) (N - d + 1) < ev (revI N v) (N - d) :=
    (revI_desc hv hd hn).2 hvd
  have hm' : N+1-k = N-d ∨ N+1-j = N-d := by omega
  have he' : N+1-k ≠ N-d+1 ∧ N+1-j ≠ N-d+1 := by omega
  have h := adj_minus_all_closed (n:=N) (N:=N) (d:=N-d) (j:=N+1-k) (k:=N+1-j)
    (v:=revI N v) hA' hd1 hd2 hm' he' hF hW' hvd'
  have m := stepTDb_mirror N (N-d) _ _ (revI N)
    (by
      intro u hu
      have hu' : u ∈ allInvs N := (mem_Kset.mp (mem_KmFin_Kset.mp hu)).1
      exact theta_rev hu' hd1 hd2)
    (by
      intro u hu
      have hu' : u ∈ allInvs N := (mem_Kset.mp (mem_KmFin_Kset.mp hu)).1
      exact revI_desc hu' hd1 hd2)
    h
  rw [E, theta_rev hv hd hn, sv_rev hde (by omega) (by omega), rev_image hA hF,
    rev_image hW hF] at m
  exact m

#print axioms adj_plus_all

end IG
