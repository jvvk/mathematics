import VertexLaw
open Set MeasureTheory
noncomputable section
namespace Corner.Duration
def first (b : Bool) (d H a : ℤ) (n : ℕ) := {w : Pattern |
  walk w d b (a+n) = walk w d b a+H ∧
  ∀ j, a < j → j < a+n → walk w d b a < walk w d b j ∧ walk w d b j < walk w d b a+H}
variable {w : Pattern} {b : Bool} {d H a : ℤ} {n m : ℕ}
lemma first_meas (b : Bool) (d H a : ℤ) (n : ℕ) : MeasurableSet (first b d H a n) := by
  have k := walk_meas b d
  simp only [first,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  refine (measurableSet_eq_fun (k _) ((k _).add measurable_const)).inter
    (MeasurableSet.iInter fun j => ?_)
  exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
    ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((measurableSet_lt (k a) (k j)).inter (measurableSet_lt (k j) ((k a).add measurable_const))))
lemma first_dep (b : Bool) (d H a : ℤ) (n : ℕ) :
    depends (first b d H a n) (pastLines b (a+n)) := by
  intro w v e
  have k (j : ℤ) (l : a ≤ j) (u : j ≤ a+n) :=
    walk_on (w:=w) (v:=v) (b:=b) l d (fun y _ t => e (show (b,y) ∈ pastLines b (a+n)
      from ⟨rfl,t.trans u⟩))
  have t := k (a+n) (by omega) le_rfl
  simp only [first,mem_ofPred_eq]
  refine and_congr (by omega) (forall_congr' fun j =>
    imp_congr_right fun l => imp_congr_right fun u => ?_)
  have := k j l.le u.le; omega
lemma first_pos (hh : 0 < H) (u : w ∈ first b d H a n) : 0 < n := by
  by_contra! e
  have k := u.1
  rw [show a+n=a by omega] at k
  omega
lemma first_unique (hh : 0 < H) (u : w ∈ first b d H a n) (v : w ∈ first b d H a m) :
    n=m := by
  have := first_pos hh u
  have := first_pos hh v
  rcases lt_trichotomy n m with t|t|t
  · exact ((v.2 (a+n) (by omega) (by omega)).2.ne u.1).elim
  · exact t
  · exact ((u.2 (a+m) (by omega) (by omega)).2.ne v.1).elim
lemma before_iff (hh : 0 < H) (u : w ∈ first b d H a n) (t : ℕ) :
    w ∈ crest b d H a t ↔ n ≤ t+1 := by
  have e : w ∈ crest b d H a t ↔ ∃ j, a+1 ≤ j ∧ j ≤ a+1 + (t:ℤ) ∧ walk w d b a+H ≤ walk w d b j ∧
        ∀ k, a+1 ≤ k → k < j → walk w d b a < walk w d b k := by
    rw [←advance_iff hh,gain_step,add_sub_cancel_left]; rfl
  rw [e]
  have := first_pos hh u
  constructor
  · rintro ⟨j,l,r,k,_⟩
    by_contra! p
    exact k.not_gt (u.2 j (by omega) (by omega)).2
  · intro k
    exact ⟨a+n,by omega,by omega,u.1.ge,fun j h g => (u.2 j h g).1⟩
lemma first_of_exc (hh : 0 < H) {c : ℤ} (e : Exc (walk w d b) a c H) :
    ∃ n, w ∈ first b d H a n ∧ a+n<c := by
  classical
  have v : ∃ n : ℕ, walk w d b (a+n) = walk w d b a + H := by
    obtain ⟨j,l,_,k⟩ := e.2.2.2
    exact ⟨(j-a).toNat,by rwa [show a+↑(j-a).toNat=j by omega]⟩
  have g := Nat.find_spec v
  have l : a < a+Nat.find v := by
    by_contra! u
    rw [show a+↑(Nat.find v)=a by omega] at g
    omega
  have t : a+↑(Nat.find v)<c := by
    obtain ⟨j,x,y,k⟩ := e.2.2.2
    have z := Nat.find_min' v (m:=(j-a).toNat) (by rwa [show a+↑(j-a).toNat=j by omega])
    omega
  refine ⟨_,⟨g,?_⟩,t⟩
  intro j hj uj
  have k := Nat.find_min v (m:=(j-a).toNat) (by omega)
  rw [show a+↑(j-a).toNat=j by omega] at k
  have z := e.2.2.1 j hj (by omega)
  omega
#print axioms first_of_exc
end Corner.Duration

