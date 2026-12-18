import LeanProofs.InvolutionGrothendieck.IGMoveRise
import LeanProofs.InvolutionGrothendieck.IGMoveStart
import LeanProofs.InvolutionGrothendieck.IGMoveBox
open IGF
namespace IG

theorem move_region {N d j k : ℕ} {v w : Inv} (D : Move N d j k v w) (p q : ℕ) :
    (∃ i, FreeRise w (sv d j) i ∧ Window i (ev w i) (sv d j) (sv d k) p q) ↔
      SurvRegion v d j k p q ∨ Strip d (ev v (d+1)) (ev v d) p q := by
  have hjk := D.hjk
  have hb := D.hbd
  have hm := D.hm
  have he := D.he
  have hdesc := D.desc
  have hd : j = d → FreeRise w (sv d j) d ∧
      (Window d (ev w d) (sv d j) (sv d k) p q ↔ Strip d (ev v (d+1)) (ev v d) p q) := by
    intro h
    have ha : ev v d = k := by rw [← h]; exact D.hvj
    have heq : sv d j = d+1 := by simp [h,sv]
    constructor
    · refine ⟨D.hd,by omega,?_,fun s a b => by omega⟩
      rw [D.hwd,D.hwj]
      unfold sv; split_ifs <;> omega
    · rw [D.hwd,heq,ha]
      unfold Window Strip
      omega
  have hB : k = d → FreeRise w (sv d j) (ev v (d+1)) ∧
      (Window (ev v (d+1)) (ev w (ev v (d+1))) (sv d j) (sv d k) p q ↔
        Strip d (ev v (d+1)) (ev v d) p q) := by
    intro h
    have ha : ev v d = j := by rw [← h]; exact D.hvk
    obtain ⟨hf,hwb⟩ := move_b D h
    refine ⟨hf,?_⟩
    have h1 : sv d k = d+1 := by simp [h,sv]
    have h2 : sv d (ev v (d+1)) = ev v (d+1) := by unfold sv; split_ifs <;> omega
    unfold Strip; rw [hwb,h1,h2,ha]
    unfold Window
    omega
  constructor
  · rintro ⟨i,hf,hw⟩
    by_cases hi : i = d
    · subst i
      have hc := hf.2.1
      have hj : j = d := by unfold sv at hc; split_ifs at hc <;> omega
      exact Or.inr ((hd hj).2.mp hw)
    by_cases h : k = d ∧ i = ev v (d+1)
    · rw [h.2] at hw
      exact Or.inr ((hB h.1).2.mp hw)
    obtain ⟨hj,hr⟩ := move_start D hf hi (fun e f => h ⟨e,f⟩)
    have hs := (move_rise D hf.1 hj hr).mp hf
    exact ((move_window D hs p q).mp (Or.inl hw)).imp_left (fun h => ⟨i,hs,h⟩)
  · rintro (⟨i,hs,hw⟩|hr)
    · have hf := (move_rise D hs.1.1 hs.1.2.1 hs.2.2).mpr hs
      rcases (move_window D hs p q).mpr (Or.inl hw) with hw'|hj'
      · exact ⟨i,hf,hw'⟩
      · rcases hm with a|a
        · exact ⟨_,(hd a).1,(hd a).2.mpr hj'⟩
        · exact ⟨_,(hB a).1,(hB a).2.mpr hj'⟩
    · rcases hm with a|a
      · exact ⟨_,(hd a).1,(hd a).2.mpr hr⟩
      · exact ⟨_,(hB a).1,(hB a).2.mpr hr⟩

#print axioms move_region
end IG
