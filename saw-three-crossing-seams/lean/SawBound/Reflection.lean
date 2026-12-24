import SawBound.Reverse
open Finset
noncomputable section
namespace SawBound
def swapPort (p : Port) : Port := (p.1,p.2.swap)
@[simp] theorem swapPort_twice (p : Port) : swapPort (swapPort p) = p := rfl

theorem turn_occ {w : Word} (h : IsBridge w) {j k : ℕ}
    (he : endX w + 1 = (j : ℤ) + k) : occupancy (turn w) j = occupancy w k := by
  unfold occupancy
  rw [turn_path h,List.filter_map,List.length_map,List.filter_reverse,List.length_reverse]
  congr 2
  funext z
  simp [centre,← endX_eq_endPt]
  omega

theorem turn_cap {w : Word} (h : IsBridge w) {i j m n : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (he : endX w = (i : ℤ)+j)
    (hc : endX w + 1 = (m : ℤ)+n) {p : Port} {g : Fin 48}
    (hh : cap w j n p g) : cap (turn w) i m (swapPort p) g := by
  refine ⟨?_,(turn_occ h hc).trans hh.2⟩
  obtain ⟨y,hy⟩ := hh.1
  change rows w j = [y,y+dy p,y+dy p+dz p] at hy
  refine ⟨(endPt w).2 - (y+dy p+dz p),?_⟩
  change rows _ _ = _
  rw [turn_rows h hi hj he,hy]
  simp [swapPort,dy,dz]
  omega

theorem turn_valid {w : Word} {l r : Side} {d : ℕ} (hd : 1 ≤ d)
    (h : Valid l r d w) : Valid (r.map swapPort) (l.map swapPort) d (turn w) := by
  have e : endX (turn w) = endX w := by rw [endX_eq_endPt,turn_end h.1,← endX_eq_endPt]
  have hpad (m : Side) : pad (m.map swapPort) = pad m := by cases m <;> rfl
  have he := h.2.1
  refine ⟨turn_bridge h.1,by rw [hpad,hpad];omega,?_,?_⟩
  · intro p hp
    obtain ⟨q,rfl,rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [show pad (some q) = 1 by rfl] at he
    exact turn_cap h.1 le_rfl (by omega) (by omega) (by omega) (h.2.2.2 q rfl)
  · intro p hp
    obtain ⟨q,rfl,rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [show pad (some q) = 1 by rfl] at he
    rw [hpad]
    exact turn_cap h.1 (by omega) le_rfl (by omega) (by omega) (h.2.2.1 q rfl)

def turnBlock {l r : Side} {d : ℕ} (hd : 1 ≤ d) (b : Block l r d) :
    Block (r.map swapPort) (l.map swapPort) d :=
  ⟨turn b.val,turn_valid hd b.property⟩

theorem raw_reflection (x : E) (l r : Side) {d : ℕ} (hd : 1 ≤ d) :
    raw x l r d = raw x (r.map swapPort) (l.map swapPort) d := by
  have e : Function.Bijective (turnBlock (l := l) (r := r) hd) := by
    constructor
    · intro a b h
      have ht : turn a.val = turn b.val := congrArg Subtype.val h
      exact Subtype.ext (by rw [← turn_sq a.property.1,ht,turn_sq b.property.1])
    · intro b
      have hv : Valid l r d (turn b.val) := by
        have hh := turn_valid hd b.property
        cases l <;> cases r <;> exact hh
      exact ⟨⟨_,hv⟩,Subtype.ext (turn_sq b.property.1)⟩
  let f := Equiv.ofBijective _ e
  let g : {b : Block l r d // True} ≃ {b : Block (r.map swapPort) (l.map swapPort) d // True} :=
    f.subtypeEquiv (fun _ => Iff.rfl)
  unfold raw weigh
  rw [← g.tsum_eq]
  apply tsum_congr
  intro b
  change x ^ cost b.val = x ^ cost (turnBlock hd b.val)
  have hl : (turn b.val.val).length = b.val.val.length := by
    obtain ⟨u,e'⟩ := starts_E b.val.property.1
    rw [e']
    simp [turn]
  unfold cost
  simp only [turnBlock,hl]
  apply congrArg (fun n : ℕ => x ^ n)
  cases l <;> cases r <;> simp [Option.elim,swapPort,Nat.sub_sub] <;> omega

theorem A_reflection (x : E) {d : ℕ} (hd : 1 ≤ d) (p q : Port) :
    A x d p q = A x d (swapPort q) (swapPort p) :=
  raw_reflection x (some p) (some q) hd

theorem C_reflection (x : E) {d : ℕ} (hd : 1 ≤ d) (p : Port) :
    raw x (some p) none d = C x d (swapPort p) :=
  raw_reflection x (some p) none hd

def flipVec (v : Vec Port) : Vec Port := fun p => v (swapPort p)
theorem adjoint_A (x : E) {d : ℕ} (hd : 1 ≤ d) (u v : Vec Port) :
    dot (act (A x d) u) (flipVec v) = dot (act (A x d) v) (flipVec u) := by
  let e : Port ≃ Port := ⟨swapPort,swapPort,swapPort_twice,swapPort_twice⟩
  simp only [dot,act,flipVec,sum_mul]
  rw [sum_comm]
  refine Fintype.sum_equiv e _ _ fun p => ?_
  refine Fintype.sum_equiv e _ _ fun q => ?_
  change u p * A x d p q * v (swapPort q) =
    v (swapPort q) * A x d (swapPort q) (swapPort p) * u p
  rw [A_reflection x hd p q]
  ac_rfl
end SawBound
