import Splice
import HeightLaw
open Set MeasureTheory
namespace Corner
variable {w v : Pattern} {e m : ℤ} {r t : Bounds} {s : Finset Site} {x : Site}
lemma loop_eq : Loop w s x ↔ component w x = ↑s := by
  constructor
  · exact fun l => Set.ext fun z => (l.mem z).symm
  · intro e
    have m (z : Site) : z ∈ s ↔ z ∈ component w x := by rw [e]; rfl
    refine ⟨?_,m⟩
    intro z hz y f
    obtain ⟨n,t⟩ := (m _).mp hz
    exact (m y).mpr ⟨n+1,Or.inr ⟨z,t,f⟩⟩
lemma loop_meas (s : Finset Site) (x : Site) : MeasurableSet {w | Loop w s x} := by
  simp only [loop_eq]; exact comp_exact x s
lemma spans_meas (r t : Bounds) (s : Finset Site) : MeasurableSet {w | Spans w r t s} := by
  rw [show {w | Spans w r t s} =
    (⋃ x : Site, {w | Loop w s x}) ∩ {_w : Pattern | ∃ f : Frame s, f.lo = r ∧ f.hi = t}
    by ext; simp [Spans]]
  exact (MeasurableSet.iUnion (loop_meas s)).inter (MeasurableSet.const _)
lemma Pair.transfer (p : Pair w e r t m) (g : EqOn w v (linesOf r t)) :
    Pair v e r t m := by
  refine ⟨p.1,p.2.1,p.2.2.1,?_⟩
  intro b
  obtain ⟨l,k,u,j,jl,jr,wj⟩ := p.2.2.2 b
  have h := local_walk g e b (show r b ≤ t b by omega) le_rfl
  refine ⟨l,by omega,?_,j,jl,jr,?_⟩
  · intro i il ir
    have := local_walk g e b il.le ir.le
    have := u i il ir
    omega
  · have := local_walk g e b jl.le jr.le
    omega
lemma Loop.transfer (p : Loop w s x) (e : ∀ z ∈ s, ∀ y, edge w z y ↔ edge v z y) :
    Loop v s x := by
  have hv : closed v s := fun z hz y t => p.hc z hz y ((e _ hz _).mpr t)
  have le {z : Site} (n : ℕ) (u : reach w x n z) : reach v x n z := by
    induction n generalizing z with
    | zero => exact u
    | succ n ih =>
      rcases u with g|⟨y,hy,m⟩
      · exact Or.inl (ih g)
      · exact Or.inr ⟨y,ih hy,(e y ((p.mem _).mpr ⟨n,hy⟩) z).mp m⟩
  refine ⟨hv,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨n,h⟩ := (p.mem _).mp hz
    exact ⟨n,le n h⟩
  · rintro ⟨n,h⟩
    induction n generalizing z with
    | zero => change z=x at h; subst z; exact (p.mem _).mpr (self _ _)
    | succ n ih =>
      rcases h with g|⟨y,hy,m⟩
      · exact ih _ g
      · exact hv y (ih _ hy) z m
lemma spans_transfer (p : Spans w r t s) (g : EqOn w v (linesOf r t)) : Spans v r t s := by
  obtain ⟨⟨o,l⟩,f,rfl,rfl⟩ := p
  refine ⟨⟨o,l.transfer ?_⟩,f,rfl,rfl⟩
  intro z hz y
  have i := g (show (true,z.1) ∈ linesOf f.lo f.hi from f.inside z hz true)
  have j := g (show (false,z.2) ∈ linesOf f.lo f.hi from f.inside z hz false)
  simp only [edge,vertical,horizontal,i,j]
def boxEvent (e m : ℤ) (r t : Bounds) (s : Finset Site) :=
  {w : Pattern | Pair w e r t m ∧ Spans w r t s}
theorem box_dep (e m : ℤ) (r t : Bounds) (s : Finset Site) :
    depends (boxEvent e m r t s) (linesOf r t) := by
  intro w v g
  exact ⟨fun h => ⟨h.1.transfer g,spans_transfer h.2 g⟩,
    fun h => ⟨h.1.transfer g.symm,spans_transfer h.2 g.symm⟩⟩
lemma walk_meas (b : Bool) (e j : ℤ) : Measurable (fun w => walk w e b j) :=
  measurable_const.mul (altitude_meas b j)
lemma fixed_exc_meas (b : Bool) (e a c m : ℤ) :
    MeasurableSet {w | Exc (walk w e b) a c m} := by
  have M := walk_meas b e
  simp only [Exc,ofPred_and,ofPred_forall,ofPred_exists,imp_iff_not_or,ofPred_or]
  refine (MeasurableSet.const _).inter ((measurableSet_eq_fun (M c) (M a)).inter
    ((MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iUnion fun j => ?_)))
  · exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((measurableSet_lt (M a) (M j)).inter (measurableSet_le (M j) ((M a).add measurable_const))))
  · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (M j) ((M a).add measurable_const)))
lemma box_meas (e m : ℤ) (r t : Bounds) (s : Finset Site) : MeasurableSet (boxEvent e m r t s) := by
  change MeasurableSet ({w | Pair w e r t m} ∩ {w | Spans w r t s})
  refine MeasurableSet.inter ?_ (spans_meas ..)
  rw [show {w | Pair w e r t m} =
      {_w : Pattern | (e=1 ∨ e= -1) ∧ compatible e r m ∧ 0 < m} ∩
      ⋂ b, {w | Exc (walk w e b) (r b) (t b) m} by ext; simp [Pair,and_assoc]]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun _ => fixed_exc_meas ..)
#print axioms box_dep
#print axioms box_meas
end Corner
