import Reversed
open Set MeasureTheory
noncomputable section
namespace Corner
variable {w v : Pattern} {d H a i x : ℤ} {b : Bool} {n : ℕ}
def pastLines (b : Bool) (x : ℤ) := {l : Line | l.1=b ∧ l.2 ≤ x}
def futureLines (b : Bool) (x : ℤ) := {l : Line | l.1=b ∧ x < l.2}
lemma walk_on {j : ℤ} (hj : a ≤ j) (d : ℤ)
    (t : ∀ y, a < y → y ≤ j → w (b,y) = v (b,y)) :
    walk w d b j - walk w d b a = walk v d b j - walk v d b a := by
  apply difference_induction hj
  intro y l u
  rw [walk_diff,walk_diff]
  simp only [dx,t y l u]
lemma ascent_dep (b : Bool) (d H a i : ℤ) (n : ℕ) :
    depends (ascent b d H a i n) (pastLines b (a+n)) := by
  intro w v e
  have h (j : ℤ) (l : a ≤ j) (u : j ≤ a+n) :=
    walk_on (w:=w) (v:=v) (b:=b) l d (fun y _ k => e (show (b,y) ∈ pastLines b (a+n)
      from ⟨rfl,k.trans u⟩))
  have r := h _ (by omega) le_rfl
  simp only [ascent,mem_ofPred_eq]
  refine and_congr (by omega) (forall_congr' fun j =>
    imp_congr_right fun l => imp_congr_right fun u => ?_)
  have := h j l.le u; omega
lemma fall_dep (b : Bool) (d H x i : ℤ) :
    depends (fall b d H x i) (futureLines b x) := by
  intro w v e
  have h (j : ℤ) (l : x ≤ j) :=
    walk_on (w:=w) (v:=v) (b:=b) l d (fun y k _ => e (show (b,y) ∈ futureLines b x
      from ⟨rfl,k⟩))
  simp only [fall,mem_iUnion,fallAt,mem_ofPred_eq]
  refine exists_congr fun n => ?_
  have r := h (x+n) (by omega)
  refine and_congr (by omega) (forall_congr' fun j =>
    imp_congr_right fun l => imp_congr_right fun _ => ?_)
  have := h j l; omega
def bridge (b : Bool) (d H a i : ℤ) (n : ℕ) :=
  ascent b d H a i n ∩ fall b d H (a+n) i
lemma bridge_sum (p q : Bias) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1) (hh : 0 < H)
    (hi : 0 ≤ i) (hu : i ≤ H) :
    HasSum (fun n => (law p q).real (bridge b d H a i n)) (ruin (effective p q b d a) H i ^ 2) := by
  have h := fall_hasSum p q b hd hh hi hu (by simp : (a+i-i)%2=a%2)
  rw [sq]
  refine (h.mul_right _).congr_fun ?_
  intro n
  have D : Disjoint (pastLines b (a+n)) (futureLines b (a+n)) :=
    Set.disjoint_left.mpr fun _ u v => v.2.not_ge u.2
  rw [bridge,disjoint_factor p q (ascend_meas ..) (fall_meas ..) (ascent_dep b d H a i n)
      (fall_dep b d H (a+n) i) D, ←ascent_mass p q hd]
  by_cases t : (n:ℤ)%2=i%2
  · rw [fall_mass p q b hd hh hi hu (show (a+n-i)%2=a%2 by omega)]
  · have z : ascent b d H a i n = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => t (ascend_parity hd h)
    simp [z]
#print axioms bridge_sum
end Corner
