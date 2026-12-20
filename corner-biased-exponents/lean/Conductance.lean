import Strata
import Pins
noncomputable section
namespace Corner
def upProb (p : ℝ) (i : ℤ) := if i%2=0 then p else 1-p
def resistance (p : ℝ) (i : ℤ) : ℝ := i + (if i%2=0 then 0 else 1-2*p)
def flux (p : ℝ) := 2*p*(1-p)
def barrierMass (p : ℝ) (H i : ℤ) := resistance p i * (resistance p H - resistance p i)
lemma resistance_diff (p : ℝ) (i : ℤ) :
    resistance p (i+1) - resistance p i = 2*(1-upProb p i) ∧
    resistance p i - resistance p (i-1) = 2*upProb p i := by
  unfold resistance upProb; push_cast
  split_ifs <;> first | omega | constructor <;> ring
lemma resistance_inc {p : ℝ} (hp : 0 < p ∧ p < 1) : StrictMono (resistance p) := by
  apply strictMono_int_of_lt_succ
  intro i
  have e := (resistance_diff p i).1
  unfold upProb at e
  split at e <;> linarith
@[simp] lemma resistance_zero (p : ℝ) : resistance p 0 = 0 := by simp [resistance]
lemma resistance_pos {p : ℝ} (hp : 0 < p ∧ p < 1) {h : ℤ} (hh : 0 < h) :
    0 < resistance p h := by simpa using resistance_inc hp hh
lemma harmonic (p : ℝ) (i : ℤ) : upProb p i * resistance p (i+1) +
    (1-upProb p i) * resistance p (i-1) = resistance p i := by
  obtain ⟨a,b⟩ := resistance_diff p i
  linear_combination (upProb p i)*a + (upProb p i-1)*b
lemma flux_pos {p : ℝ} (hp : 0 < p ∧ p < 1) : 0 < flux p :=
  mul_pos (by linarith) (by linarith)
lemma barrier_shift (p : ℝ) (H i : ℤ) :
    upProb p i * barrierMass p H (i+1) + (1-upProb p i) * barrierMass p H (i-1) =
      barrierMass p H i - 2 * flux p := by
  obtain ⟨a,b⟩ := resistance_diff p i
  unfold barrierMass
  rw [show resistance p (i+1) = resistance p i + 2*(1-upProb p i) by linarith,
      show resistance p (i-1) = resistance p i - 2*upProb p i by linarith]
  unfold upProb flux
  split <;> ring
def success (p : ℝ) (H : ℤ) : ℕ → ℤ → ℝ
  | 0,i => if H ≤ i then 1 else 0
  | t+1,i => if H ≤ i then 1 else if i ≤ 0 then 0 else
      upProb p i * success p H t (i+1) + (1-upProb p i) * success p H t (i-1)
lemma success_bound {p : ℝ} (hp : 0 < p ∧ p < 1) (H i : ℤ) (t : ℕ) :
    0 ≤ success p H t i ∧ success p H t i ≤ 1 := by
  induction t generalizing i with
  | zero => rw [success]; split <;> norm_num
  | succ t ih =>
    have a : 0 ≤ upProb p i := by unfold upProb; split <;> linarith
    have b : 0 ≤ 1-upProb p i := by unfold upProb; split <;> linarith
    rw [success]
    split_ifs
    · norm_num
    · norm_num
    exact ⟨add_nonneg (mul_nonneg a (ih _).1) (mul_nonneg b (ih _).1),
      by linarith [mul_le_of_le_one_right a (ih (i+1)).2,mul_le_of_le_one_right b (ih (i-1)).2]⟩
#print axioms barrier_shift
end Corner
