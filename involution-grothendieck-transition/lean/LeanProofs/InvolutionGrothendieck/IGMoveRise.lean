import LeanProofs.InvolutionGrothendieck.IGMoveCmp
namespace IG
open IGF

theorem move_rise {N d j k : ℕ} {v w : Inv} (D : Move N d j k v w) {i : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hr : k = d → ev v (d+1) < i) :
    FreeRise w (sv d j) i ↔ Survives v d j k i := by
  have hjk := D.hjk
  have hm := D.hm
  have hj : j ≤ d := by omega
  have hp : sv d j = j ∨ (j = d ∧ sv d j = d+1) := by unfold sv; split_ifs <;> omega
  have hcmp : ev w i < ev w (sv d j) ↔ ev v i < ev v j := by
    rw [D.hwj,D.hvj]; exact move_cmp D hi hij hr
  have hdc : ev w d < ev w i ↔ ev v (d+1) < ev v i := by
    rw [D.hwd,D.low i hi (by omega),sv_lt_away D.hbd (D.nd i hi hij)]
  constructor
  · rintro ⟨_,_,hci,hbl⟩
    refine ⟨⟨hi,hij,hcmp.mp hci,fun s a b c => hbl s a (by omega) ((move_between D hi a b hr).2 c)⟩,?_,hr⟩
    intro h
    have hk : ev v d = k := h ▸ D.hvj
    have hkd : ev w d < ev w (sv d j) := by
      rw [D.hwd,D.hwj,← hk]
      have hb := D.hbd
      have hdesc := D.desc
      have hn := D.he
      unfold sv; split_ifs <;> omega
    have hneq : ev v i ≠ ev v (d+1) := by
      intro he
      have := ev_invol D.hv hi (lt_trans (show i < d by omega) D.hn).le
      rw [he,D.hbi] at this
      omega
    by_contra hh
    have hlow : ev w i < ev w d := by
      rw [D.hwd,D.low i hi (by omega),sv_lt_away (D.nd i hi hij) D.hbd]
      omega
    exact hbl d (by omega) (by rw [h]; simp [sv]) ⟨hlow,hkd⟩
  · rintro ⟨⟨_,_,hc,hbl⟩,hl,_⟩
    refine ⟨hi,by omega,hcmp.mpr hc,?_⟩
    intro s a b c
    by_cases h : s < j
    · exact hbl s a h ((move_between D hi a h hr).1 c)
    · have he : s = d := by omega
      rw [he] at c
      exact (not_lt_of_ge ((hdc.mpr (hl (by omega))).le)) c.1

#print axioms move_rise
end IG
