import Scalar
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1800000
variable {h i : ℕ} {p : ℝ}
def scaleFactor (p : ℝ) (h : ℕ) := 2*(h:ℝ)*weight p h / flux p
def visit (p : ℝ) (h i : ℕ) :=
  let a := resistance p i
  (2*a - (1/resistance p h + 1/resistance p (h+1))*a^2)/flux p
def traverse (p : ℝ) (h i : ℕ) :=
  let a := resistance p i
  let b := resistance p (i+1)
  2 + 2*upProb p i * ((2*a - (1/resistance p h + 1/resistance p (h+1))*a*b)/flux p)
lemma recip (hp : 0 < p ∧ p < 1) (hh : 0 < h) :
    1/resistance p h + 1/resistance p (h+1) = 2 / mid p h := by
  have a := resistance_pos hp (show 0 < (h:ℤ) by omega)
  have b := resistance_pos hp (show 0 < (h:ℤ)+1 by omega)
  unfold mid
  field_simp; ring
lemma visit_eq (hp : 0 < p ∧ p < 1) (hh : 0 < h) (i : ℕ) :
    visit p h i = scaleFactor p h * visitShape p h i := by
  have a := flux_pos hp
  have b := (mid_range hp hh).1
  unfold visit
  rw [recip hp hh]
  unfold scaleFactor weight visitShape mesh
  field_simp
lemma traverse_eq (hp : 0 < p ∧ p < 1) (hh : 0 < h) (i : ℕ) :
    traverse p h i = scaleFactor p h * (2*upProb p i * crossShape p h i) := by
  have a := flux_pos hp
  have b := (mid_range hp hh).1
  have f : flux p = 2*upProb p i*(1-upProb p i) := by
    unfold flux upProb; split <;> ring
  have g := (resistance_diff p i).1
  unfold traverse crossShape
  rw [recip hp hh,show resistance p (i+1) = resistance p i + 2*(1-upProb p i) by linarith]
  unfold scaleFactor weight mesh
  dsimp only
  field_simp
  rw [f]
  ring
@[simp] lemma visit_zero (p : ℝ) (h : ℕ) : visit p h 0 = 0 := by simp [visit]
def rawHalf (p q : ℝ) (h : ℕ) :=
  ∑ i ∈ Finset.range h, traverse p h i * visit q h (h-i)
def rawTotal (p q : ℝ) (h : ℕ) := rawHalf p q h + rawHalf q p h
def pairScale (p q : ℝ) (h : ℕ) := (h:ℝ)*scaleFactor p h*scaleFactor q h
lemma scale_cancels (hp : 0 < p ∧ p < 1) {q : ℝ} (hq : 0 < q ∧ q < 1) (hh : 0 < h) :
    (h:ℝ)*excursionMass p h*excursionMass q h *pairScale p q h = 4*eta p h*eta q h := by
  rw [eta_eq hp hh,eta_eq hq hh]
  unfold pairScale scaleFactor; ring
#print axioms traverse_eq
end Corner.Mesh
