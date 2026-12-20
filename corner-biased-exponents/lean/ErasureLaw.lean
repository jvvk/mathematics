import Families
open MeasureTheory Set
noncomputable section
namespace Corner
abbrev Bounds := Bool → ℤ
def linesOf (r t : Bounds) := {l : Line | r l.1 < l.2 ∧ l.2 ≤ t l.1}
def leap (r t j : ℤ) := if j ≤ r then j else j + (t-r)
def skip (r t : Bounds) (u : Line) : Line := (u.1,leap (r u.1) (t u.1) u.2)
def eraseLines (r t : Bounds) (w : Pattern) := w ∘ skip r t
variable {r t : Bounds}
lemma leap_inj {a c : ℤ} (k : a ≤ c) : Function.Injective (leap a c) := by
  intro x y h; unfold leap at h; split_ifs at h <;> omega
lemma skip_inj (k : r ≤ t) : Function.Injective (skip r t) := by
  rintro ⟨b,x⟩ ⟨d,y⟩ e
  simp only [skip,Prod.mk.injEq] at e
  obtain ⟨rfl,e⟩ := e
  rw [leap_inj (k b) e]
lemma skip_avoids (r t : Bounds) (i : Line) : skip r t i ∉ linesOf r t := by
  simp only [linesOf,mem_ofPred_eq,skip,leap]
  split <;> omega
lemma erase_meas (r t : Bounds) : Measurable (eraseLines r t) :=
  Measurable.of_eval fun i => measurable_pi_apply (skip r t i)
theorem erase_law (p q : Bias) (k : r ≤ t) :
    (law p q).map (eraseLines r t) = law p q := by
  classical
  let f : Line ↪ Line := ⟨_,skip_inj k⟩
  let g := Function.invFun f
  have li : Function.LeftInverse g f := Function.leftInverse_invFun f.injective
  apply Measure.eq_infinitePi (coin p q)
  intro s T m
  have e : eraseLines r t ⁻¹' Set.pi (s : Set Line) T =
      Set.pi (↑(s.map f) : Set Line) (fun j => T (g j)) := by
    ext w
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_map]
    constructor
    · rintro h j ⟨i,hi,rfl⟩; rw [li i]; exact h i hi
    · intro h i hi
      have u := h (f i) ⟨i,hi,rfl⟩
      rw [li i] at u; exact u
  rw [Measure.map_apply (erase_meas _ _) (MeasurableSet.pi (Finset.countable_toSet _)
    (fun i _ => m i)),e,law,Measure.infinitePi_pi _ (fun i _ => m _),Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [li i]; rfl
theorem erase_independent (p q : Bias) (k : r ≤ t) {D E : Set Pattern}
    (m : MeasurableSet D) (n : MeasurableSet E) (u : depends D (linesOf r t)) :
    (law p q).real (D ∩ eraseLines r t ⁻¹' E) = (law p q).real D * (law p q).real E := by
  have h : depends (eraseLines r t ⁻¹' E) (linesOf r t)ᶜ := by
    intro w v e
    have l : eraseLines r t w = eraseLines r t v := funext fun j =>
      e (show skip r t j ∈ (linesOf r t)ᶜ from skip_avoids r t j)
    rw [mem_preimage,mem_preimage,l]
  rw [disjoint_factor p q m ((erase_meas r t) n) u h disjoint_compl_right]
  congr 1
  unfold Measure.real
  rw [←Measure.map_apply (erase_meas _ _) n,erase_law p q k]
#print axioms erase_independent
end Corner
