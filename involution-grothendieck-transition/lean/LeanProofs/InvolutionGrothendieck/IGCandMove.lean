import LeanProofs.InvolutionGrothendieck.IGFarData

open IGF

namespace IG

theorem cand_move {N d j k : ℕ} {v w : Inv} (D : FarData N d j k v w)
    {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) :
    Candidate w d j k (sv d i) ↔ Candidate v d j k i := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := D.V
  have hj : j ≠ d ∧ j ≠ d+1 ∧ k ≠ d ∧ k ≠ d+1 := by
    rcases D.far with h | h <;> omega
  have hr := D.rel i hi hiN
  have h1 : sv d i < j ↔ i < j := sv_lt_fix hj.1 hj.2.1
  have h2 : ev w (sv d i) < k ↔ ev v i < k := by
    rw [hr]; exact sv_lt_fix hj.2.2.1 hj.2.2.2
  have h3 : sv d i < d+2 ↔ i < d+2 := sv_lt_fix (by omega) (by omega)
  have h4 : ev w (sv d i) ≤ d+2 ↔ ev v i ≤ d+2 := by
    rw [hr]
    have := sv_lt_fix (d := d) (x := ev v i) (a := d+3) (by omega) (by omega)
    omega
  have h5 : d+2 < j → (ev w (d+2) = d+2 ↔ ev v (d+2) = d+2) := by
    intro h
    have hh := D.rel (d+2) (by omega) (by omega)
    have e : sv d (d+2) = d+2 := by
      unfold sv; split_ifs <;> omega
    rw [e] at hh
    rw [hh]
    unfold sv
    split_ifs <;> omega
  have hs := (sv_range D.hd D.hn hi hiN).1
  unfold Candidate
  constructor
  · rintro ⟨_, b, c, e⟩
    exact ⟨hi, h1.1 b, h2.1 c,
      fun hj2 hev hlt hle => e hj2 ((h5 hj2).2 hev) (h3.2 hlt) (h4.2 hle)⟩
  · rintro ⟨_, b, c, e⟩
    exact ⟨hs, h1.2 b, h2.2 c,
      fun hj2 hev hlt hle => e hj2 ((h5 hj2).1 hev) (h3.1 hlt) (h4.1 hle)⟩

end IG

#print axioms IG.cand_move
