import CornerUpper
import Selection
import LoopMass
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def choiceAt (n : ℕ) := slow true 1 (tall n) 0 (spanTime n) ∩
  slow false 1 (tall n) 0 (spanTime n)
lemma choice_price (p q : Bias) {n : ℕ} (u : 0<n) :
    retain p * retain q ≤ (n:ℝ)^4 * (law p q).real (choiceAt n) := by
  let z : Fin (n^2) × Fin (n^2) := (⟨0,by positivity⟩,⟨0,by positivity⟩)
  simpa [selected,z,startAt,choiceAt] using select_lower p q u z
lemma choice_record {w : Pattern} {n : ℕ} (u : 0<n) (e : w ∈ choiceAt n) :
    ∃ m, spanTime n < m ∧ w ∈ record (some 0) m (tall n) := by
  have h : (0:ℤ)<tall n := by unfold tall; positivity
  have v : compatible 1 0 (tall n) := by simp [compatible,tall]; omega
  have g : w ∈ loopAt 1 (tall n) 0 := by
    rw [loopAt_eq (Or.inl rfl) h v]
    exact ⟨e.1.1,e.2.1⟩
  obtain ⟨c,z⟩ := (loopAt_iff ..).mp g
  obtain ⟨s,x⟩ := z.exists_spanning
  refine ⟨diam 0 c,?_,1,0,c,z,⟨by simp [tag],s,x,by simp [Cut.seen,root]⟩,rfl⟩
  have r := slow_length h e.1 (z.2.2.2 true)
  apply lt_of_lt_of_le _ (le_max_left _ _)
  simp only [Pi.zero_apply]; omega
lemma choices_disjoint {i j : ℕ} (u : 0 < i) (v : 0<j) (ne : i≠j) :
    Disjoint (choiceAt i) (choiceAt j) := by
  apply disjoint_left.mpr
  intro w x y
  obtain ⟨_,_,g⟩ := choice_record u x
  obtain ⟨_,_,f⟩ := choice_record v y
  have t := (record_unique g f).2
  unfold tall at t
  omega
end Corner.Duration
