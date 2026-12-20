import Summit
open Set MeasureTheory
namespace Corner
variable {w : Pattern} {b : Bool} {a H d : ℤ}
lemma advance_iff (_hh : 0 < H) (t : ℕ) (x u : ℤ) :
    w ∈ advance b d H t x (walk w d b x - u) ↔
      ∃ j, x ≤ j ∧ j ≤ x + (t:ℤ) ∧ u+H ≤ walk w d b j ∧
        ∀ k, x ≤ k → k < j → u < walk w d b k := by
  induction t generalizing x with
  | zero =>
    rw [advance,mem_ofPred_eq]
    constructor
    · exact fun e => ⟨x,le_rfl,by omega,by omega,by intros; omega⟩
    · rintro ⟨j,l,r,e,_⟩
      rw [show j=x by omega] at e; omega
  | succ t ih =>
    rw [advance]
    split
    · exact iff_of_true (mem_univ _) ⟨x,le_rfl,by omega,by omega,by intros; omega⟩
    split
    · refine iff_of_false (notMem_empty _) ?_
      rintro ⟨j,l,r,e,h⟩
      rcases l.eq_or_lt with rfl|g
      · omega
      · have := h _ le_rfl g; omega
    rw [mem_ofPred_eq,show walk w d b x - u + gain d x (w (b,x+1)) =
        walk w d b (x+1) - u by rw [gain_step]; ring,ih]
    constructor
    · rintro ⟨j,l,r,e,h⟩
      refine ⟨j,by omega,by omega,e,?_⟩
      intro k m n
      rcases m.eq_or_lt with rfl|g
      · omega
      · exact h k (by omega) n
    · rintro ⟨j,l,r,e,h⟩
      have u' : x ≠ j := by rintro rfl; omega
      exact ⟨j,by omega,by omega,e,fun k m n => h k (by omega) n⟩
lemma summit_iff (hh : 0 < H) :
    w ∈ summit b d H a ↔ ∃ j, a < j ∧ walk w d b a + H ≤ walk w d b j ∧
      ∀ k, a < k → k < j → walk w d b a < walk w d b k := by
  have k (t : ℕ) : w ∈ crest b d H a t ↔
      ∃ j, a+1 ≤ j ∧ j ≤ a+1 + (t:ℤ) ∧ walk w d b a+H ≤ walk w d b j ∧
        ∀ k, a+1 ≤ k → k < j → walk w d b a < walk w d b k := by
    rw [←advance_iff hh,gain_step,add_sub_cancel_left]; rfl
  rw [summit,mem_iUnion]
  simp only [k]
  constructor
  · rintro ⟨t,j,l,_,e,g⟩
    exact ⟨j,l,e,g⟩
  · rintro ⟨j,l,e,g⟩
    exact ⟨(j-a).toNat,j,l,by omega,e,g⟩
lemma summit_meas (b : Bool) (d H a : ℤ) : MeasurableSet (summit b d H a) := by
  apply MeasurableSet.iUnion
  intro t
  have e : crest b d H a t =
      ⋃ v : Bool, {w : Pattern | w (b,a+1) = v} ∩ advance b d H t (a+1) (gain d a v) := by
    ext; simp [crest,choice]
  rw [e]
  exact MeasurableSet.iUnion fun v =>
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter (advance_meas ..)
#print axioms summit_iff
end Corner
