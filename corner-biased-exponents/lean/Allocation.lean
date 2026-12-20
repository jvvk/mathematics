import Owner
open Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
open Classical in
def fee (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) (s : Finset Site) (z : Cell)
    (r t : Bounds) : ℝ≥0∞ := if owns w d h a z r t s then s.card else 0
def allocated (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) (s : Finset Site) :=
  ∑ m ∈ range h, ∑ B : Phase, ∑ j ∈ indices (phaseAt d a) B h m,
    ∑' r : Bounds, ∑' t : Bounds, fee w d h a s (m,B,j) r t
variable {w : Pattern} {d : ℤ} {a c : Bounds} {h : ℕ} {s : Finset Site}
lemma fee_sum (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) (z : Cell) :
    contributions d h a z w =
      ∑' s : Finset Site, ∑' r : Bounds, ∑' t : Bounds, fee w d h a s z r t := by
  conv => rhs; rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [ENNReal.tsum_comm]
  by_cases k : eligible a r (rises (phaseAt d a) h z)
  · simp only [piece,k,ite_true,markLen]
    refine tsum_congr fun t => tsum_congr fun s => ?_
    by_cases b : w ∈ boxEvent (signed d (phaseAt d a) h z) z.1 r t s ∩
        containsAt d h a r t (rises (phaseAt d a) h z)
    · rw [countMark,Set.indicator_of_mem b,fee,ite_eq_left (show owns w d h a z r t s from ⟨k,b⟩)]
    · rw [countMark,Set.indicator_of_notMem b,fee,ite_eq_right (show ¬owns w d h a z r t s from fun u => b u.2)]
  · simp [piece,k,fee,owns]
lemma allocation_sum (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) :
    removedLen d h a w = ∑' s, allocated w d h a s := by
  simp only [allocated,removedLen,fee_sum,sum_exchange]
lemma unpaid (e : ∀ z, valid (phaseAt d a) h z → ∀ r t, ¬ owns w d h a z r t s) :
    allocated w d h a s = 0 := by
  refine sum_eq_zero fun m hm => sum_eq_zero fun B _ => sum_eq_zero fun j hj =>
    ENNReal.tsum_eq_zero.mpr fun r => ENNReal.tsum_eq_zero.mpr fun t => ?_
  exact ite_eq_right (e (m,B,j) ⟨mem_range.mp hm,hj⟩ r t)
lemma paid (hd : d=1 ∨ d= -1) {z : Cell} (v : valid (phaseAt d a) h z)
    {r t : Bounds} (k : owns w d h a z r t s) :
    allocated w d h a s = ↑s.card := by
  obtain ⟨m,B,j⟩ := z
  have e {l : ℕ} {C : Phase} {i : ℕ} (hl : l ∈ range h) (hi : i ∈ indices (phaseAt d a) C h l)
      (u y : Bounds) (b : ¬(l=m ∧ C=B ∧ i=j ∧ u=r ∧ y=t)) :
      fee w d h a s (l,C,i) u y = 0 := by
    apply ite_eq_right
    intro g
    obtain ⟨eq,h1,h2⟩ := owns.unique g k hd ⟨mem_range.mp hl,hi⟩ v
    simp only [Prod.mk.injEq] at eq
    exact b ⟨eq.1,eq.2.1,eq.2.2,h1,h2⟩
  have hm : m ∈ range h := mem_range.mpr v.1
  have hj : j ∈ indices (phaseAt d a) B h m := v.2
  unfold allocated
  rw [sum_eq_single_of_mem m hm,sum_eq_single_of_mem B (mem_univ _),sum_eq_single_of_mem j hj,
    tsum_eq_single r,tsum_eq_single t]
  · exact ite_eq_left k
  · exact fun y hy => e hm hj r y (fun u => hy u.2.2.2.2)
  · exact fun u hu => ENNReal.tsum_eq_zero.mpr fun y => e hm hj u y (fun v => hu v.2.2.2.1)
  · exact fun i hi ne => ENNReal.tsum_eq_zero.mpr fun u => ENNReal.tsum_eq_zero.mpr fun y =>
      e hm hi u y (fun v => ne v.2.2.1)
  · exact fun C _ ne => sum_eq_zero fun i hi => ENNReal.tsum_eq_zero.mpr fun u =>
      ENNReal.tsum_eq_zero.mpr fun y => e hm hi u y (fun v => ne v.2.1)
  · exact fun l hl ne => sum_eq_zero fun C _ => sum_eq_zero fun i hi => ENNReal.tsum_eq_zero.mpr fun u =>
      ENNReal.tsum_eq_zero.mpr fun y => e hl hi u y (fun v => ne v.1)
theorem allocation (p : Pair w d a c h) :
    removedLen d h a w = ∑ s ∈ inners w d a c h, (s.card:ℝ≥0∞) := by
  rw [allocation_sum,tsum_eq_sum (s:=inners w d a c h)]
  · refine sum_congr rfl fun s hs => ?_
    obtain ⟨z,v,r,t,k⟩ := has_owner p ((p.inner_iff s).mp hs)
    exact paid p.1 v k
  · exact fun s hs => unpaid fun z v _ _ k => hs ((p.inner_iff s).mpr (k.inner v p))
#print axioms allocation
end Corner.Mesh

