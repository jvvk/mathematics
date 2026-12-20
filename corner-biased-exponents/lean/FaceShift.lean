import HeightMass
open Set
noncomputable section
namespace Corner
def faceMap (u : ℤ) : ℤ ≃ ℤ where
  toFun x := if u%2=0 then x+u else u-1-x
  invFun x := if u%2=0 then x-u else u-1-x
  left_inv := by intro x; split_ifs <;> simp
  right_inv := by intro x; split_ifs <;> simp
lemma face_step (u : Site) (w : Pattern) (j : ℤ) :
    dx (pull u w) true j = altitude w true (faceMap u.1 j) -
      altitude w true (faceMap u.1 (j-1)) := by
  simp only [faceMap,Equiv.coe_fn_mk]
  by_cases g : u.1%2=0
  · simp only [g,ite_true,show j-1+u.1=j+u.1-1 by omega,alt_step]
    simp only [dx,pull,Function.comp_apply,relabel,Equiv.coe_fn_mk,shift,g,ite_true,show (j+u.1)%2=j%2 by omega]
  · have t := alt_step w true (u.1-j)
    rw [show u.1-j-1=u.1-1-j by omega] at t
    simp only [ite_eq_right g,show u.1-1-(j-1)=u.1-j by omega]
    simp only [dx,pull,Function.comp_apply,relabel,shift,Equiv.coe_fn_mk,ite_true,ite_eq_right g] at t ⊢
    split_ifs at * <;> omega
lemma face_alt (u : Site) (w : Pattern) (j : ℤ) :
    altitude (pull u w) true j = altitude w true (faceMap u.1 j) - altitude w true (faceMap u.1 0) := by
  have e (x : ℤ) := (alt_step (pull u w) true x).trans (face_step u w x)
  induction j using Int.induction_on with
  | zero => simp [altitude,trail]
  | succ n ih => have t := e (↑n+1); rw [add_sub_cancel_right] at t; omega
  | pred n ih => have t := e (-↑n); omega
def covered (w : Pattern) (x : Site) (i : ℤ) :=
  (∃ y ∈ component w x, y.1 ≤ i+1) ∧ ∃ z ∈ component w x, i ≤ z.1
lemma covered_shift (u : Site) (w : Pattern) (x : Site) (i : ℤ) :
    covered (pull u w) x i ↔ covered w (move u x) (faceMap u.1 i) := by
  unfold covered
  rw [←comp_image]
  simp only [Set.exists_mem_image]
  simp only [move,faceMap,shift,Equiv.coe_fn_mk,Equiv.prodCongr_apply,Prod.map_fst]
  by_cases g : u.1%2=0
  · simp only [ite_eq_left g]
    constructor <;> rintro ⟨⟨z,hz,e⟩,y,hy,l⟩ <;>
      exact ⟨⟨z,hz,by omega⟩,y,hy,by omega⟩
  · simp only [ite_eq_right g]
    rw [and_comm]
    constructor <;> rintro ⟨⟨z,hz,e⟩,y,hy,l⟩ <;>
      exact ⟨⟨z,hz,by omega⟩,y,hy,by omega⟩
lemma covered_frame {w : Pattern} {x : Site} {s : Finset Site} (l : Loop w s x)
    (f : Frame s) (i : ℤ) : covered w x i ↔ f.lo true ≤ i ∧ i ≤ f.hi true := by
  constructor
  · rintro ⟨⟨y,hy,e⟩,z,hz,t⟩
    have k : f.lo true < y.1 := (f.inside y ((l.mem _).mpr hy) true).1
    have u : z.1 ≤ f.hi true := (f.inside z ((l.mem _).mpr hz) true).2
    omega
  · intro e
    obtain ⟨y,hy,k⟩ := f.left true
    obtain ⟨z,hz,t⟩ := f.right true
    change y.1 = _ at k
    change z.1 = _ at t
    exact ⟨⟨y,(l.mem _).mp hy,by omega⟩,z,(l.mem _).mp hz,by omega⟩
#print axioms covered_frame
end Corner

