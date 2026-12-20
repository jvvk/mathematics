import Expected
import Counting
open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
namespace Corner
lemma walk_band {w v : Pattern} {b : Bool} (e : EqOn w v (band b)) (d : ℤ) :
    walk w d b = walk v d b := by
  funext x
  have t (u : Bool) (n : ℕ) : trail w (b,u) n = trail v (b,u) n := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold increment
    rw [e (show line (b,u) j ∈ band b from rfl)]
  simp only [walk,altitude,t]
lemma visit_dep (b : Bool) (d H a c i j : ℤ) :
    depends (atVisit b d H a c i j) (band b) := by
  intro w v e
  simp only [atVisit,single,mem_inter_iff,mem_ofPred_eq,walk_band e d]
lemma step_dep (b : Bool) (d H a c i j : ℤ) :
    depends (atStep b d H a c i j) (band b) := by
  intro w v e
  simp only [atStep,single,mem_inter_iff,mem_ofPred_eq,low,walk_band e d]
def fixedPair (d H : ℤ) (a c : Bounds) :=
  single true d H (a true) (c true) ∩ single false d H (a false) (c false)
lemma fixed_iff (w : Pattern) (b : Bool) (d H : ℤ) (a c : Bounds) :
    w ∈ fixedPair d H a c ↔ w ∈ single b d H (a b) (c b) ∧
      w ∈ single (!b) d H (a (!b)) (c (!b)) := by
  cases b <;> simp [fixedPair,and_comm]
def sideMean (p q : Bias) (b : Bool) (d H : ℤ) (a c : Bounds) (i : ℤ) :=
  visitMean p q b d H (a b) (c b) i * stepMean p q (!b) d H (a (!b)) (c (!b)) (H-i)
lemma side_pos (p q : Bias) (b : Bool) (d H : ℤ) (a c : Bounds) (i : ℤ) :
    0 ≤ sideMean p q b d H a c i :=
  mul_nonneg (sum_nonneg fun _ _ => measureReal_nonneg) (sum_nonneg fun _ _ => measureReal_nonneg)
def counted (D : Set Pattern) (f : Pattern → ℕ) :=
  D.indicator (fun w => (f w:ℝ≥0∞))
lemma side_integral (p q : Bias) (b : Bool) (d H : ℤ) (a c : Bounds) (i : ℤ) :
    Mean p q (counted (fixedPair d H a c) (fun w =>
      visits w d a c b i * steps w d a c (!b) (H-i))) (sideMean p q b d H a c i) := by
  have g : Disjoint (band b) (band (!b)) := by
    apply Set.disjoint_left.mpr
    intro j h e
    have t : b = !b := (show j.1=b from h).symm.trans e
    cases b <;> contradiction
  have e := independent_marks (Finset.Ioo (a b) (c b)) (Finset.Ioc (a (!b)) (c (!b))) p q
    (atVisit_meas b d H (a b) (c b) i) (atStep_meas (!b) d H (a (!b)) (c (!b)) (H-i))
    (fun j k => disjoint_factor p q (atVisit_meas ..) (atStep_meas ..)
      (visit_dep b d H _ _ _ j) (step_dep (!b) d H _ _ _ k) g)
  apply e.replace
  intro w
  have u : w ∈ fixedPair d H a c ↔ _ := fixed_iff w b d H a c
  by_cases h : w ∈ single b d H (a b) (c b)
  · by_cases v : w ∈ single (!b) d H (a (!b)) (c (!b))
    · rw [counted,indicator_of_mem (u.mpr ⟨h,v⟩)]
      unfold visits steps
      rw [Nat.cast_mul,←Finset.sum_boole,←Finset.sum_boole]
      congr 1
      · apply sum_congr rfl
        intro j hj
        simp [countMark,atVisit,h,(Finset.mem_Ioo.mp hj).1,(Finset.mem_Ioo.mp hj).2,indicator]
      · apply sum_congr rfl
        intro j _
        simp [countMark,atStep,v,indicator]
    · simp [counted,u,v,countMark,atStep,indicator]
  · simp [counted,u,h,countMark,atVisit,indicator]
#print axioms side_integral
end Corner
