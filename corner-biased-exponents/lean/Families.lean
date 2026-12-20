import ExcursionMass
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Corner
abbrev coords (s : Set Line) := ⨆ i ∈ s,
  MeasurableSpace.comap (fun w : Pattern => w i) (inferInstanceAs (MeasurableSpace Bool))
def depends (D : Set Pattern) (s : Set Line) := ∀ w v : Pattern, EqOn w v s → (w ∈ D ↔ v ∈ D)
lemma restricted_meas {D : Set Pattern} {s : Set Line} (m : MeasurableSet D)
    (r : depends D s) : MeasurableSet[coords s] D := by
  classical
  let g (w : Pattern) : Pattern := fun i => if i ∈ s then w i else false
  have e : g ⁻¹' D = D := by
    ext w; exact r (g w) w (fun i hi => by simp [g,hi])
  have h : Measurable[coords s, inferInstance] g := by
    let _ : MeasurableSpace Pattern := coords s
    apply Measurable.of_eval (X:=fun _ : Line => Bool)
    intro i
    by_cases u : i ∈ s
    · simp only [g,u,ite_true]
      rw [measurable_iff_comap_le]
      exact le_iSup_of_le i (le_iSup_of_le u le_rfl)
    · simp only [g,u,ite_false]; exact fun X _ => MeasurableSet.const (false ∈ X)
  rw [←e]; exact h m
lemma disjoint_factor (p q : Bias) {D E : Set Pattern} {s t : Set Line}
    (m : MeasurableSet D) (n : MeasurableSet E) (r : depends D s)
    (u : depends E t) (v : Disjoint s t) :
    (law p q).real (D ∩ E) = (law p q).real D * (law p q).real E := by
  let M (i : Line) := MeasurableSpace.comap (fun w : Pattern => w i)
    (inferInstanceAs (MeasurableSpace Bool))
  have L (i : Line) : M i ≤ (inferInstanceAs (MeasurableSpace Pattern)) :=
    (measurable_pi_apply i).comap_le
  have I : iIndep M (law p q) :=
    iIndepFun_infinitePi (P:=coin p q) (X:=fun _ x => x) (fun _ => measurable_id)
  have k : Indep (coords s) (coords t) (law p q) := indep_iSup_of_disjoint L I v
  have a := k.indepSet_of_measurableSet (restricted_meas m r) (restricted_meas n u)
  rw [Measure.real,a.measure_inter_eq_mul,ENNReal.toReal_mul]; rfl
def band (b : Bool) := {l : Line | l.1 = b}
lemma axis_dep (b : Bool) (d H a : ℤ) : depends (excursionEvent b d H a) (band b) := by
  intro w v e
  have h (x : ℤ) : walk w d b x = walk v d b x := by
    have t (r : Bool) (n : ℕ) : trail w (b,r) n = trail v (b,r) n := by
      apply Finset.sum_congr rfl
      intro i _
      unfold increment
      rw [e (show line (b,r) i ∈ band b from rfl)]
    simp only [walk,altitude,t]
  simp only [excursionEvent,mem_ofPred_eq,funext h]
lemma excursion_meas (b : Bool) (d H a : ℤ) : MeasurableSet (excursionEvent b d H a) := by
  have m (x : ℤ) : Measurable (fun w => walk w d b x) :=
    measurable_const.mul (altitude_meas b x)
  simp only [excursionEvent,Exc,ofPred_exists,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  apply MeasurableSet.iUnion
  intro c
  refine (MeasurableSet.const _).inter ((measurableSet_eq_fun (m c) (m a)).inter
    ((MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iUnion fun j => ?_)))
  · exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((measurableSet_lt (m a) (m j)).inter (measurableSet_le (m j) ((m a).add measurable_const))))
  · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (m j) ((m a).add measurable_const)))
theorem pair_probability (p q : Bias) {d H : ℤ} (hd : d=1 ∨ d= -1) (hh : 0 < H) (a y : ℤ) :
    (law p q).real (excursionEvent true d H a ∩ excursionEvent false d H y) =
      excursionMass (effective p q true d a) H * excursionMass (effective p q false d y) H := by
  have dis : Disjoint (band true) (band false) := Set.disjoint_left.mpr
    fun l u v => (by decide : true ≠ false) ((show l.1 = true from u).symm.trans v)
  rw [disjoint_factor p q (excursion_meas ..) (excursion_meas ..) (axis_dep true d H a) (axis_dep false d H y) dis,
      excursion_probability p q hd hh,excursion_probability p q hd hh]
#print axioms pair_probability
end Corner
