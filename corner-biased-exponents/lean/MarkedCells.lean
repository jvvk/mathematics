import TicketSum
open MeasureTheory Set
noncomputable section
namespace Corner.Duration
variable {o : Mark} {n m h g : ℕ} {w : Pattern}
lemma record_unique (u : w ∈ record o n h) (v : w ∈ record o m g) : n=m ∧ h=g := by
  obtain ⟨d,a,c,p,t,rfl⟩ := u
  obtain ⟨e,b,f,q,s,rfl⟩ := v
  obtain ⟨rfl,rfl,_,z⟩ := mark_unique p q t s
  exact ⟨rfl,by omega⟩
lemma record_valid (u : w ∈ record o n h) : Odd n ∧ 0<h := by
  obtain ⟨d,a,c,p,⟨_,s,⟨⟨x,l⟩,f,rfl,rfl⟩,_⟩,rfl⟩ := u
  exact ⟨l.odd f,by have := p.2.2.1; omega⟩
def cells (o : Mark) (n : ℕ) (S : Set ℕ) := ⋃ h : S, record o n h
def beyond (o : Mark) (n : ℕ) (S : Set ℕ) := {w | ∃ m, n < m ∧ w ∈ cells o m S}
def mass (p q : Bias) (o : Mark) (n : ℕ) := (law p q).real (cells o n univ)
variable {S : Set ℕ}
lemma cell_mem : w ∈ cells o n S ↔ ∃ h ∈ S, w ∈ record o n h := by
  simp [cells]
lemma cells_meas (o : Mark) (n : ℕ) (S : Set ℕ) : MeasurableSet (cells o n S) :=
  MeasurableSet.iUnion fun _ => record_meas ..
lemma cells_sum (p q : Bias) (o : Mark) (n : ℕ) (S : Set ℕ) :
    HasSum (fun h : S => (law p q).real (record o n h)) ((law p q).real (cells o n S)) := by
  apply event_sum p q (E:= fun h : S => record o n h) (fun _ => record_meas ..)
  intro i j e
  exact disjoint_left.mpr fun _ a b => e (Subtype.ext (record_unique a b).2)
lemma cells_forward (p q : Bias) (o : Mark) {K : ℝ} (a : n ≤ m) (r : n%2=m%2)
    (k : 0 ≤ K) (dif : ∀ h ∈ S, n=m ∨ (10≤h ∧ (m:ℝ)-n ≤ K*(h:ℝ)^2)) :
    Real.exp (-(256*K)) * (law p q).real (cells o n S) ≤
      4 * (law p q).real (cells o m S) := by
  apply hasSum_le _ ((cells_sum p q o n S).mul_left _) ((cells_sum p q o m S).mul_left _)
  rintro ⟨h,t⟩
  rcases dif h t with e|⟨u,v⟩
  · subst m
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff.mpr (by linarith : -(256*K)≤0)).trans
      (by norm_num : (1:ℝ)≤4)) measureReal_nonneg
  · exact Cut.forward p q o u a r v
#print axioms cells_forward
end Corner.Duration

