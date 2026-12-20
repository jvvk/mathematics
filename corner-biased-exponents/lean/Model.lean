import Mathlib

/- Independent line labels. true denotes the even choice. The first index of
   the product is true for a column and false for a row. -/
noncomputable section
namespace Corner
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
abbrev Line := Bool × ℤ
abbrev Site := ℤ × ℤ
abbrev Pattern := Line → Bool
abbrev Bias := Set.Ioo (0:ℝ) 1
def chance (p : Bias) : unitInterval := ⟨p.val,p.property.1.le,p.property.2.le⟩
def biasAt (p q : Bias) (l : Line) := if l.1 then p else q
def coin (p q : Bias) (l : Line) := bernoulliMeasure true false (chance (biasAt p q l))
instance (p q : Bias) (l : Line) : IsProbabilityMeasure (coin p q l) := by
  unfold coin; infer_instance
def law (p q : Bias) : Measure Pattern := Measure.infinitePi (coin p q)
instance (p q : Bias) : IsProbabilityMeasure (law p q) := by unfold law; infer_instance

lemma cylinder (p q : Bias) (s : Finset Line) (a : Pattern) :
    law p q {w | ∀ i ∈ s, w i = a i} = ∏ i ∈ s, coin p q i {a i} := by
  exact Measure.infinitePi_pi (coin p q) (s:=s) (t:=fun i => {a i}) (by intros; measurability)

def partner (b : Bool) (k : ℤ) : ℤ :=
  if k % 2 = (if b then 0 else 1) then k+1 else k-1
lemma partner_sq (b : Bool) (k : ℤ) : partner b (partner b k) = k := by
  cases b <;> simp only [partner,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> omega
lemma partner_ne (b : Bool) (k : ℤ) : partner b k ≠ k := by unfold partner; split <;> omega
def vertical (w : Pattern) (x : Site) : Site := (x.1,partner (w (true,x.1)) x.2)
def horizontal (w : Pattern) (x : Site) : Site := (partner (w (false,x.2)) x.1,x.2)
def edge (w : Pattern) (x y : Site) := y = vertical w x ∨ y = horizontal w x
lemma degree (w : Pattern) (x : Site) :
    vertical w x ≠ horizontal w x ∧ ¬edge w x x := by
  simp [edge,vertical,horizontal,Prod.ext_iff,(partner_ne _ _).symm,partner_ne]
lemma edge_symm (w : Pattern) {x y : Site} : edge w x y → edge w y x := by
  rintro (rfl|rfl)
  · left; simp [vertical,partner_sq]
  · right; simp [horizontal,partner_sq]

def reach (w : Pattern) (x : Site) : ℕ → Site → Prop
  | 0,y => y = x
  | n+1,y => reach w x n y ∨ ∃ z, reach w x n z ∧ edge w z y
def component (w : Pattern) (x : Site) := {y | ∃ n, reach w x n y}
lemma edge_meas (x y : Site) : MeasurableSet {w | edge w x y} := by
  have v : Measurable (fun w : Pattern => vertical w x) :=
    measurable_const.prodMk ((measurable_of_countable (fun b => partner b x.2)).comp
      (measurable_pi_apply (true,x.1)))
  have h : Measurable (fun w : Pattern => horizontal w x) :=
    ((measurable_of_countable (fun b => partner b x.1)).comp
      (measurable_pi_apply (false,x.2))).prodMk measurable_const
  exact (measurableSet_eq_fun measurable_const v).union (measurableSet_eq_fun measurable_const h)

lemma reach_meas (x y : Site) (n : ℕ) : MeasurableSet {w | reach w x n y} := by
  induction n generalizing y with
  | zero => simp only [reach]; exact MeasurableSet.const _
  | succ n ih =>
    simp only [reach,ofPred_or,ofPred_exists,ofPred_and]
    exact (ih y).union (MeasurableSet.iUnion fun z => (ih z).inter (edge_meas z y))
lemma member_meas (x y : Site) : MeasurableSet {w | y ∈ component w x} := by
  change MeasurableSet {w | ∃ n, reach w x n y}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion (reach_meas x y)

def boxDist (x y : Site) := max (x.1-y.1).natAbs (x.2-y.2).natAbs
def long (x : Site) (n : ℕ) : Set Pattern :=
  {w | ∃ y z, y ∈ component w x ∧ z ∈ component w x ∧ n < boxDist y z}
def exactDiam (x : Site) (n : ℕ) : Set Pattern := long x (n-1) \ long x n
lemma long_meas (x : Site) (n : ℕ) : MeasurableSet (long x n) := by
  simp only [long,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun z =>
    (member_meas x y).inter ((member_meas x z).inter (MeasurableSet.const _))
lemma diam_meas (x : Site) (n : ℕ) : MeasurableSet (exactDiam x n) :=
  (long_meas _ _).diff (long_meas _ _)
lemma self (w : Pattern) (x : Site) : x ∈ component w x := ⟨0,rfl⟩
lemma finite_iff (w : Pattern) (x : Site) :
    (component w x).Finite ↔ ∃ n, w ∉ long x n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := ((h.prod h).image (fun p => boxDist p.1 p.2)).bddAbove
    exact ⟨n,fun ⟨y,z,a,b,c⟩ => c.not_ge (hn ⟨(y,z),⟨a,b⟩,rfl⟩)⟩
  · rintro ⟨n,h⟩
    apply ((finite_Icc (x.1-n) (x.1+n)).prod (finite_Icc (x.2-n) (x.2+n))).subset
    intro y hy
    have a : boxDist x y ≤ n := le_of_not_gt fun k => h ⟨x,y,self w x,hy,k⟩
    simp only [mem_prod,mem_Icc]
    unfold boxDist at a; omega
lemma finite_meas (x : Site) : MeasurableSet {w | (component w x).Finite} := by
  simp only [finite_iff,ofPred_exists]
  exact MeasurableSet.iUnion fun n => (long_meas x n).compl
#print axioms cylinder
#print axioms finite_iff
end Corner

