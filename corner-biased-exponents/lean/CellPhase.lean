import Grid
noncomputable section
namespace Corner.Mesh
variable {A : Phase} {h : ℕ} {z : Cell} {a r : Bounds} {d : ℤ}
lemma diff_bound (x y : Bool) : bitDiff x y ≤ 1 := by unfold bitDiff; split <;> omega
def chooseBit (A : Phase) (b : Bool) := if b then A.1 else A.2
lemma grid_parity (v : valid A h z) (b : Bool) :
    (bitDiff (chooseBit A b) (chooseBit z.2.1 b) : ℤ) =
      (rises A h z b + (if backwards A h z then 1 else 0))%2 := by
  obtain ⟨u,t,j⟩ := valid_iff.mp v
  have k := diff_bound A.1 z.2.1.1
  have l := diff_bound A.2 z.2.1.2
  unfold indexChild at j
  unfold width backwards at t
  cases g : reverseChild A z.2.1 h z.1 <;>
    have e := g <;> simp [reverseChild] at e <;> cases b <;>
    simp [chooseBit,rises,axisI,width,backwards,g] at t j ⊢ <;> omega
lemma bit_at_coord (a : Bounds) (d : ℤ) (b : Bool) :
    chooseBit (phaseAt d a) b = bitAt d (a b) := by cases b <;> rfl
def parityRise (a r i : Bounds) := ∀ b, (r b - a b)%2 = i b%2
lemma cell_phase (hd : d=1 ∨ d= -1) (v : valid (phaseAt d a) h z)
    (k : parityRise a r (rises (phaseAt d a) h z)) :
    phaseAt (signed d (phaseAt d a) h z) r = z.2.1 := by
  have e (b : Bool) :
      chooseBit (phaseAt (signed d (phaseAt d a) h z) r) b = chooseBit z.2.1 b := by
    apply diff_inj (chooseBit (phaseAt d a) b)
    have t := grid_parity v b
    rw [bit_at_coord,bit_at_coord]
    rw [bit_at_coord] at t
    have u := diff_mod (a b) (r b) d (signed d (phaseAt d a) h z)
    have l := k b
    unfold signed at *
    split_ifs at * <;> omega
  exact Prod.ext (e true) (e false)
lemma compat_child {e : ℤ} {m : ℕ} {i : Bounds} (hd : d=1 ∨ d= -1)
    (g : compatible d a h) (f : permitted d h e m i) (k : parityRise a r i) :
    compatible e r m := by
  have x := k true
  have y := k false
  unfold compatible at g ⊢
  rcases f with ⟨_,⟨t,_,v⟩|⟨t,_,v⟩⟩ <;> split_ifs at * <;> omega
#print axioms cell_phase
end Corner.Mesh

