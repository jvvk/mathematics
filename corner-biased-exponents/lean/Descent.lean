import Marked
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Corner
def fallAt (b : Bool) (d H x i : ℤ) (n : ℕ) := {w : Pattern |
  walk w d b (x+n) = walk w d b x-i ∧
    ∀ j, x ≤ j → j < x+n →
      walk w d b x-i < walk w d b j ∧ walk w d b j < walk w d b x-i+H}
def fall (b : Bool) (d H x i : ℤ) := ⋃ n, fallAt b d H x i n
variable {w : Pattern} {b : Bool} {d H x i : ℤ} {n : ℕ}
lemma fallAt_meas (b : Bool) (d H x i : ℤ) (n : ℕ) :
    MeasurableSet (fallAt b d H x i n) := by
  have m := walk_meas b d
  simp only [fallAt,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  refine (measurableSet_eq_fun (m _) ((m _).sub measurable_const)).inter
    (MeasurableSet.iInter fun j => ?_)
  exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
    ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
    ((measurableSet_lt ((m _).sub measurable_const) (m j)).inter
      (measurableSet_lt (m j) (((m _).sub measurable_const).add measurable_const))))
lemma fall_meas (b : Bool) (d H x i : ℤ) : MeasurableSet (fall b d H x i) :=
  MeasurableSet.iUnion (fallAt_meas b d H x i)
lemma fall_time {k : ℕ} (a : w ∈ fallAt b d H x i n) (c : w ∈ fallAt b d H x i k) :
    n = k := by
  obtain ⟨t,u⟩ := a
  obtain ⟨e,f⟩ := c
  rcases lt_trichotomy n k with l|l|l
  · have := f (x+n) (by omega) (by omega); omega
  · exact l
  · have := u (x+k) (by omega) (by omega); omega
lemma fall_parity (hd : d=1 ∨ d= -1) (a : w ∈ fallAt b d H x i n) :
    (n:ℤ)%2=i%2 := by
  have j := walk_parity hd w b (x+n)
  have k := walk_parity hd w b x
  rw [a.1] at j; omega
lemma fall_iff (hd : d=1 ∨ d= -1) (_hh : 0 < H) (hi : 0 ≤ i) :
    w ∈ fall b d H x i ↔ ∃ j, x ≤ j ∧ walk w d b j ≤ walk w d b x-i ∧
      ∀ k, x ≤ k → k < j → walk w d b k < walk w d b x-i+H := by
  classical
  rw [fall,mem_iUnion]
  constructor
  · rintro ⟨n,e,u⟩
    exact ⟨x+n,by omega,e.le,fun k a b => (u k a b).2⟩
  · rintro ⟨j,l,f,u⟩
    have h : ∃ n : ℕ, walk w d b (x+n) ≤ walk w d b x-i :=
      ⟨(j-x).toNat,by rwa [show x+↑(j-x).toNat=j by omega]⟩
    let t := x + ↑(Nat.find h)
    have a : x ≤ t := by unfold t; omega
    have z : t ≤ j := by
      have := Nat.find_min' h (m:=(j-x).toNat) (by rwa [show x+↑(j-x).toNat=j by omega])
      unfold t; omega
    have before (k : ℤ) (kl : x ≤ k) (ku : k < t) : walk w d b x-i < walk w d b k := by
      have p := Nat.find_min h (m:=(k-x).toNat) (by unfold t at ku; omega)
      rw [show x+↑(k-x).toNat=k by omega] at p
      omega
    have endpt : walk w d b t = walk w d b x-i := by
      have q : walk w d b t ≤ walk w d b x-i := Nat.find_spec h
      rcases a.eq_or_lt with e|e
      · rw [e] at q ⊢; omega
      · have := before (t-1) (by omega) (by omega)
        have := walk_step hd w b t; omega
    exact ⟨Nat.find h,endpt,fun k kl ku => ⟨before k kl ku,u k kl (lt_of_lt_of_le ku z)⟩⟩
lemma fall_union (hd : d=1 ∨ d= -1) (hh : 0 < H) (hi : 0 ≤ i) (x : ℤ) (b : Bool) :
    fall b d H x i = ⋃ n, advance b (-d) H n x (H-i) := by
  ext w
  have e (t : ℕ) : w ∈ advance b (-d) H t x (H-i) ↔
      ∃ j, x ≤ j ∧ j ≤ x + (t:ℤ) ∧ walk w d b j ≤ walk w d b x-i ∧
        ∀ k, x ≤ k → k < j → walk w d b k < walk w d b x-i+H := by
    have k := advance_iff (w:=w) (b:=b) (d:= -d) hh t x (walk w (-d) b x-(H-i))
    rw [sub_sub_cancel] at k
    rw [k]
    simp only [walk,neg_mul]
    exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (by omega) (forall_congr' fun k =>
        imp_congr_right fun _ => imp_congr_right fun _ => by omega)))
  rw [fall_iff hd hh hi,mem_iUnion]
  simp only [e]
  exact ⟨fun ⟨j,l,v,u⟩ => ⟨(j-x).toNat,j,l,by omega,v,u⟩,fun ⟨_,j,l,_,v,u⟩ => ⟨j,l,v,u⟩⟩
#print axioms fall_union
end Corner
