import LeanProofs.InvolutionGrothendieck.IGCandidate
import LeanProofs.InvolutionGrothendieck.IGCandMove

open IGF

namespace IG

theorem regular_rise {N d j k : ℕ} {v w : Inv} (D : FarData N d j k v w)
    (hr : Regular v d j k) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) :
    FreeRise w j (sv d i) ↔ FreeRise v j i := by
  rw [cand_rise (d:=d) D.W, cand_rise (d:=d) D.V]
  obtain ⟨_, _, _, _, hjk, hkN, _⟩ := D.V
  have hb : ∀ y s, Candidate y d j k s → 1 ≤ s ∧ s ≤ N := by
    intro y s hs
    obtain ⟨h1, h2, _⟩ := hs
    exact ⟨h1, by omega⟩
  have hrel := D.rel
  constructor
  · rintro ⟨hC, hall⟩
    have hCi := (cand_move D hi hiN).1 hC
    obtain ⟨hid, hvd⟩ := cand_away D hr hCi
    refine ⟨hCi, fun s hs his hlt => ?_⟩
    obtain ⟨hs1, hsN⟩ := hb v s hs
    obtain ⟨hsd, hvsd⟩ := cand_away D hr hs
    refine hall (sv d s) ((cand_move D hs1 hsN).2 hs) ((sv_lt_away hid hsd).2 his) ?_
    rw [hrel i hi hiN, hrel s hs1 hsN]
    exact (sv_lt_away hvd hvsd).2 hlt
  · rintro ⟨hCi, hall⟩
    obtain ⟨hid, hvd⟩ := cand_away D hr hCi
    refine ⟨(cand_move D hi hiN).2 hCi, fun s hs his hlt => ?_⟩
    obtain ⟨hs1, hsN⟩ := hb w s hs
    obtain ⟨ht1, htN⟩ := sv_range D.hd D.hn hs1 hsN
    have hs' : Candidate w d j k (sv d (sv d s)) := by
      rw [sv_invol]; exact hs
    have hCt := (cand_move D ht1 htN).1 hs'
    obtain ⟨htd, hvtd⟩ := cand_away D hr hCt
    have hit : i < sv d s :=
      (sv_lt_away hid htd).1 (by rw [sv_invol]; exact his)
    refine hall (sv d s) hCt hit ?_
    have h2 := hrel (sv d s) ht1 htN
    rw [sv_invol] at h2
    rw [hrel i hi hiN, h2] at hlt
    exact (sv_lt_away hvd hvtd).1 hlt

end IG

#print axioms IG.regular_rise
