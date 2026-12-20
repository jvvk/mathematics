import Split
open Finset
noncomputable section
namespace Corner.Mesh
abbrev Cell := ℕ × Phase × ℕ
def backwards (A : Phase) (h : ℕ) (z : Cell) := reverseChild A z.2.1 h z.1
def width (A : Phase) (h : ℕ) (z : Cell) := h-z.1-(if backwards A h z then 1 else 0)
def axisI (A : Phase) (h : ℕ) (z : Cell) (b : Bool) :=
  let j := if b then z.2.2 else width A h z-z.2.2
  if backwards A h z then h-j else j
def rises (A : Phase) (h : ℕ) (z : Cell) (b : Bool) : ℤ := axisI A h z b
def indices (A B : Phase) (h m : ℕ) :=
  (range (width A h (m,B,0)+1)).filter (fun j => j%2=indexChild A B h m)
def valid (A : Phase) (h : ℕ) (z : Cell) := z.1<h ∧ z.2.2 ∈ indices A z.2.1 h z.1
def signed (d : ℤ) (A : Phase) (h : ℕ) (z : Cell) := if backwards A h z then -d else d
variable {A B : Phase} {h m j : ℕ} {z : Cell} {a r : Bounds} {d e : ℤ}
lemma valid_iff : valid A h z ↔ z.1<h ∧ z.2.2 ≤ width A h z ∧
    z.2.2%2=indexChild A z.2.1 h z.1 := by
  simp only [valid,indices,mem_filter,mem_range,Nat.lt_succ_iff]; rfl
lemma axis_bound (v : valid A h z) (b : Bool) : axisI A h z b ≤ h := by
  obtain ⟨u,t,_⟩ := valid_iff.mp v
  cases b <;> cases g : backwards A h z <;> simp [axisI,width,g] at t ⊢ <;> omega
lemma sign_good (hd : d=1 ∨ d= -1) :
    signed d A h z=1 ∨ signed d A h z= -1 := by unfold signed; split <;> omega
lemma allowed (v : valid A h z) (k : ∀ b, 0 < axisI A h z b) (d : ℤ) :
    permitted d h (signed d A h z) z.1 (rises A h z) := by
  obtain ⟨u,t,_⟩ := valid_iff.mp v
  cases g : backwards A h z
  · refine ⟨by omega,Or.inl ⟨by simp [signed,g],fun b => by have := k b; unfold rises; omega,?_⟩⟩
    simp [rises,axisI,width,g] at t ⊢
    omega
  · refine ⟨by omega,Or.inr ⟨by simp [signed,g],?_,?_⟩⟩
    · intro b; cases b <;> simp [rises,axisI,width,g] at t ⊢ <;> omega
    · simp [rises,axisI,width,g] at t ⊢; omega
lemma diff_val (x y : Bool) : bitDiff x y = (x.toNat+y.toNat)%2 := by
  cases x <;> cases y <;> decide
lemma diff_mod (x y d e : ℤ) :
    (bitDiff (bitAt d x) (bitAt e y) : ℤ) =
      (y-x+(if e=1 then 0 else 1)+(if d=1 then 0 else 1))%2 := by
  have := bit_parity d x
  have := bit_parity e y
  rw [diff_val]; omega
lemma diff_inj (x y t : Bool) (v : bitDiff x y=bitDiff x t) : y=t := by
  cases x <;> cases y <;> cases t <;> simp_all [bitDiff]
#print axioms allowed
end Corner.Mesh

