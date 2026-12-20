import Shifting
noncomputable section
namespace Corner.Mesh
def bitAt (d x : ℤ) := decide (¬(x%2=0 ↔ d=1))
def phaseAt (d : ℤ) (a : Bounds) : Phase := (bitAt d (a true),bitAt d (a false))
def orient (A : Phase) (h : ℕ) : ℤ :=
  if (A.1.toNat + A.2.toNat + h)%2=0 then 1 else -1
def start (A : Phase) (h : ℕ) (b : Bool) : ℤ :=
  if (if b then A.1 else A.2) = decide (orient A h = 1) then -1 else 0
lemma orient_sign (A : Phase) (h : ℕ) : orient A h=1 ∨ orient A h= -1 := by
  unfold orient; split <;> simp
lemma start_compat (A : Phase) (h : ℕ) : compatible (orient A h) (start A h) h := by
  obtain ⟨x,y⟩ := A
  cases x <;> cases y <;> simp [compatible,start,orient] <;> split_ifs <;> omega
lemma start_phase (A : Phase) (h : ℕ) : phaseAt (orient A h) (start A h) = A := by
  obtain ⟨x,y⟩ := A
  rcases orient_sign (x,y) h with e|e <;> cases x <;> cases y <;>
    simp [phaseAt,start,bitAt,e]
lemma bit_parity (d x : ℤ) :
    (bitAt d x).toNat = (x + (if d=1 then 0 else 1))%2 := by
  simp [bitAt,Bool.toNat]; split_ifs <;> omega
lemma phase_sign {a : Bounds} {d : ℤ} {h : ℕ} (hd : d=1 ∨ d= -1) (g : compatible d a h) :
    orient (phaseAt d a) h = d := by
  have u := bit_parity d (a true)
  have v := bit_parity d (a false)
  unfold compatible at g
  simp only [orient,phaseAt]
  rcases hd with rfl|rfl <;> simp only [ite_true,show (-1:ℤ) ≠ 1 by decide,ite_false] at * <;> split_ifs <;> omega
lemma bit_eq {d x y : ℤ} : bitAt d x = bitAt d y ↔ x%2 = y%2 := by
  constructor
  · intro e
    have k := bit_parity d x
    rw [e] at k
    have := bit_parity d y
    omega
  · intro e; simp [bitAt,e]
def W (p q : Bias) (A : Phase) (h : ℕ) :=
  outerWeight p q (orient A h) (start A h) h
lemma W_nonneg (p q : Bias) (A : Phase) (h : ℕ) : 0 ≤ W p q A h :=
  ENNReal.toReal_nonneg
theorem weight_at (p q : Bias) {a : Bounds} {d : ℤ} {h : ℕ}
    (hd : d=1 ∨ d= -1) (g : compatible d a h) :
    outerWeight p q d a h = W p q (phaseAt d a) h := by
  have e := phase_sign hd g
  have t := start_phase (phaseAt d a) h
  rw [e] at t
  rw [W,e]
  apply weight_parity
  intro b
  apply bit_eq (d:=d) |>.mp
  cases b
  · exact congrArg Prod.snd t.symm
  · exact congrArg Prod.fst t.symm
lemma phase_x (p q : Bias) (d : ℤ) (a : Bounds) :
    effective p q true d (a true) = phase p (phaseAt d a).1 := by
  simp [phaseAt,bitAt,phase,effective,marginal]
lemma phase_y (p q : Bias) (d : ℤ) (a : Bounds) :
    effective p q false d (a false) = phase q (phaseAt d a).2 := by
  simp [phaseAt,bitAt,phase,effective,marginal]
#print axioms weight_at
end Corner.Mesh

