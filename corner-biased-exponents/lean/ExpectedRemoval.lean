import MarkedMass
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
def eachMass (p q : Bias) (A : Phase) (h : ℕ) (z : Cell) :=
  let x := phase p A.1
  let y := phase q A.2
  excursionMass x h * excursionMass y h *
    (visit x h (axisI A h z true) * visit y h (axisI A h z false) * W p q z.2.1 z.1)
def contributions (d : ℤ) (h : ℕ) (a : Bounds) (z : Cell) (w : Pattern) :=
  ∑' r : Bounds, piece d h a z r w
def removedLen (d : ℤ) (h : ℕ) (a : Bounds) (w : Pattern) :=
  ∑ m ∈ range h, ∑ B : Phase, ∑ j ∈ indices (phaseAt d a) B h m, contributions d h a (m,B,j) w
variable {d : ℤ} {h : ℕ} {a : Bounds} {z : Cell}
lemma contributions_mean (p q : Bias) (hd : d=1 ∨ d= -1) (g : compatible d a h)
    (v : valid (phaseAt d a) h z) :
    Mean p q (contributions d h a z) (eachMass p q (phaseAt d a) h z) ∧
      0 ≤ eachMass p q (phaseAt d a) h z := by
  let A := phaseAt d a
  have u := point_sum p q true (a true) hd (axis_bound v true)
  have t := point_sum p q false (a false) hd (axis_bound v false)
  rw [phase_x] at u
  rw [phase_y] at t
  have S := (two_sums true u t (fun _ => point_pos ..) (fun _ => point_pos ..)).mul_left
    (W p q z.2.1 z.1)
  have eq : HasSum (fun r => W p q z.2.1 z.1 * pointPair p q d h a r (rises A h z))
      (eachMass p q A h z) := by
    unfold eachMass
    dsimp only [A]
    rw [←mul_assoc,mul_comm _ (W ..),←mul_mul_mul_comm]
    exact S
  have nn (r : Bounds) := mul_nonneg (W_nonneg p q z.2.1 z.1)
    (pair_pos p q d h a r (rises A h z))
  exact ⟨Mean.sum (piece_mean p q hd g v) nn eq,eq.nonneg nn⟩
theorem removed_mean (p q : Bias) (hd : d=1 ∨ d= -1) (g : compatible d a h) :
    let A := phaseAt d a
    let x := phase p A.1
    let y := phase q A.2
    Mean p q (removedLen d h a)
      (excursionMass x h * excursionMass y h * ∑ m ∈ range h, rawRemoval x y A (W p q) h m) ∧
    0 ≤ excursionMass x h * excursionMass y h * ∑ m ∈ range h, rawRemoval x y A (W p q) h m := by
  intro A x y
  have t (m : ℕ) (hm : m ∈ range h) (B : Phase) (j : ℕ) (hj : j ∈ indices A B h m) :=
    contributions_mean p q hd g (z:=(m,B,j)) ⟨mem_range.mp hm,hj⟩
  have u (m : ℕ) (hm : m ∈ range h) (B : Phase) :=
    Mean.finite (indices A B h m) (fun j hj => (t m hm B j hj).1) (fun j hj => (t m hm B j hj).2)
  have r (m : ℕ) (hm : m ∈ range h) (B : Phase) :=
    sum_nonneg (s:=indices A B h m) (fun j hj => (t m hm B j hj).2)
  have k (m : ℕ) (hm : m ∈ range h) := Mean.finite univ (fun B _ => u m hm B) (fun B _ => r m hm B)
  have l (m : ℕ) (hm : m ∈ range h) := sum_nonneg (s:=univ) fun B _ => r m hm B
  simp only [rawRemoval,rawKernel,gridSum,sum_mul,mul_sum]
  exact ⟨Mean.finite _ k l,sum_nonneg l⟩
#print axioms removed_mean
end Corner.Mesh

