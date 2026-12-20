import Traversal
open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
namespace Corner
def Mean (p q : Bias) (F : Pattern → ℝ≥0∞) (a : ℝ) : Prop :=
  Measurable F ∧ (∫⁻ w, F w ∂law p q) = ENNReal.ofReal a
variable {p q : Bias} {F G : Pattern → ℝ≥0∞} {x y : ℝ}
lemma Mean.replace (h : Mean p q F x) (e : ∀ w, G w = F w) : Mean p q G x := by
  rw [funext e]; exact h
lemma Mean.sum {ι : Type} [Countable ι] {f : ι → Pattern → ℝ≥0∞} {g : ι → ℝ}
    (a : ∀ i, Mean p q (f i) (g i)) (b : ∀ i, 0 ≤ g i) (c : HasSum g x) :
    Mean p q (fun w => ∑' i, f i w) x := by
  constructor
  · exact Measurable.tsum fun i => (a i).1
  · rw [lintegral_tsum (fun i => (a i).1.aemeasurable),←c.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg b c.summable]
    exact tsum_congr fun i => (a i).2
lemma Mean.finite {ι : Type} (s : Finset ι) {f : ι → Pattern → ℝ≥0∞} {g : ι → ℝ}
    (a : ∀ i ∈ s, Mean p q (f i) (g i)) (b : ∀ i ∈ s, 0 ≤ g i) :
    Mean p q (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, g i) := by
  constructor
  · exact Finset.measurable_fun_sum s fun i hi => (a i hi).1
  · rw [lintegral_finsetSum s (fun i hi => (a i hi).1),ENNReal.ofReal_sum_of_nonneg b]
    exact sum_congr rfl fun i hi => (a i hi).2
lemma Mean.plus (h : Mean p q F x) (k : Mean p q G y) (a : 0 ≤ x) (b : 0 ≤ y) :
    Mean p q (fun w => F w + G w) (x+y) := by
  exact ⟨h.1.add k.1,by rw [lintegral_add_left h.1,h.2,k.2,ENNReal.ofReal_add a b]⟩
def countMark (D : Set Pattern) (k : ℕ) := D.indicator (fun _ => (k:ℝ≥0∞))
lemma mark_mean (p q : Bias) {D : Set Pattern} (m : MeasurableSet D) (k : ℕ) :
    Mean p q (countMark D k) ((law p q).real D * k) := by
  refine ⟨measurable_const.indicator m,?_⟩
  unfold countMark
  rw [lintegral_indicator_const m,ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal,ENNReal.ofReal_natCast,mul_comm]
lemma unit_mean (p q : Bias) {D : Set Pattern} (m : MeasurableSet D) :
    Mean p q (countMark D 1) ((law p q).real D) := by simpa using mark_mean p q m 1
lemma independent_marks {α β : Type} (s : Finset α) (t : Finset β)
    {A : α → Set Pattern} {B : β → Set Pattern} (p q : Bias)
    (ma : ∀ i, MeasurableSet (A i)) (mb : ∀ j, MeasurableSet (B j))
    (e : ∀ i j, (law p q).real (A i ∩ B j) = (law p q).real (A i)*(law p q).real (B j)) :
    Mean p q (fun w => (∑ i ∈ s, countMark (A i) 1 w)*(∑ j ∈ t, countMark (B j) 1 w))
      ((∑ i ∈ s, (law p q).real (A i)) * (∑ j ∈ t, (law p q).real (B j))) := by
  simp_rw [sum_mul,mul_sum]
  refine Mean.finite _ (fun i _ => ?_) (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg measureReal_nonneg measureReal_nonneg)
  refine Mean.finite _ (fun j _ => ?_) (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
  rw [←e]
  apply (unit_mean p q ((ma i).inter (mb j))).replace
  intro w
  by_cases u : w ∈ A i <;> by_cases v : w ∈ B j <;> simp [countMark,u,v]
#print axioms independent_marks
end Corner
