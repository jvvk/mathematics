import TicketUnique
open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
def group (o : Mark) (b l : Bool) (n h m : ℕ) :=
  ⋃ f : {f : Cut // f.valid o b l n h}, f.val.ticket b l m (root o)
lemma group_sum (p q : Bias) (o : Mark) (b l : Bool) {n m : ℕ} (h : ℕ) (e : n ≤ m) :
    HasSum (fun f : {f : Cut // f.valid o b l n h} =>
      (law p q).real (f.val.ticket b l m (root o))) ((law p q).real (group o b l n h m)) := by
  apply event_sum p q (E:=fun f : {f : Cut // f.valid o b l n h} => f.val.ticket b l m (root o))
    (fun _ => ticket_meas ..)
  intro i j k
  exact Set.disjoint_left.mpr fun _ u v => k (Subtype.ext
    (ticket_unique (i.property.later e) (j.property.later e) u v))
lemma group_subset (o : Mark) (b l : Bool) {n m : ℕ} (h : ℕ) (e : n ≤ m) :
    group o b l n h m ⊆ record o m h := by
  intro w r
  obtain ⟨⟨f,t⟩,u⟩ := mem_iUnion.mp r
  have d := t.later e
  refine ⟨f.d,f.start b l m,f.stop b l m,?_,⟨d.2.2.1,u.2.2.2⟩,diam_eq d⟩
  rw [←d.1]; exact u.1
theorem forward (p q : Bias) (o : Mark) {n m h : ℕ} {K : ℝ}
    (big : 10 ≤ h) (a : n ≤ m) (r : n%2=m%2) (dif : (m:ℝ)-n ≤ K*(h:ℝ)^2) :
    Real.exp (-(256*K)) * (law p q).real (record o n h) ≤
      4 * (law p q).real (record o m h) := by
  have cover : record o n h ⊆ ⋃ z : Bool × Bool, group o z.1 z.2 n h n := by
    intro w u
    obtain ⟨b,l,f,k,t⟩ := covered u
    exact mem_iUnion.mpr ⟨(b,l),mem_iUnion.mpr ⟨⟨f,k⟩,t⟩⟩
  have u := (measureReal_mono cover (measure_ne_top (law p q) _)).trans
    (measureReal_iUnion_fintype_le _)
  apply le_trans (mul_le_mul_of_nonneg_left u (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply le_trans (b:=∑ _i : Bool × Bool, (law p q).real (record o m h))
  · apply Finset.sum_le_sum
    rintro ⟨b,l⟩ _
    apply le_trans _ (measureReal_mono (group_subset o b l h a) (measure_ne_top (law p q) _))
    apply hasSum_le _ ((group_sum p q o b l h (le_refl n)).mul_left _) (group_sum p q o b l h a)
    rintro ⟨f,k⟩
    exact compare p q f b l _ (k.1.symm ▸ big) a r (by rw [k.1]; exact dif) k.2.2.2.1
  · simp [Fintype.card_prod]
#print axioms forward
end Corner.Duration.Cut

