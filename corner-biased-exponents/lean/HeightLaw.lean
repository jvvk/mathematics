import Diameter
import Exponent
import FiniteLoops
open MeasureTheory Set Filter
open scoped Topology Function
noncomputable section
namespace Corner
variable {w : Pattern} {s : Finset Site} {x : Site}
lemma frame_unique (f g : Frame s) : f.lo = g.lo ∧ f.hi = g.hi := by
  have lt (f g : Frame s) (b : Bool) : f.lo b ≤ g.lo b ∧ g.hi b ≤ f.hi b := by
    obtain ⟨z,hz,k⟩ := g.left b
    obtain ⟨r,hr,m⟩ := g.right b
    have l := (f.inside z hz b).1
    have u := (f.inside r hr b).2
    omega
  exact ⟨funext fun b => le_antisymm (lt f g b).1 (lt g f b).1,
    funext fun b => le_antisymm (lt g f b).2 (lt f g b).2⟩
lemma altitude_meas (b : Bool) (j : ℤ) : Measurable (fun w => altitude w b j) := by
  have t (r : Ray) (n : ℕ) : Measurable (fun w => trail w r n) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_of_countable (fun a => if i%2=0 then sign a else -sign a)).comp
      (measurable_pi_apply (line r i))
  unfold altitude; split <;> exact t _ _
lemma level_meas (x : Site) : Measurable (fun w => level w x) := by
  rw [show (fun w => level w x) = (fun w =>
    altitude w true x.1 + (altitude w false x.2 -
    (if x.2%2 = (if w (true,x.1) then 0 else 1) then 0 else dx w false x.2)) -
    max 0 (dx w true x.1)) by funext w; rw [level,foot_value]]
  have dxm (b : Bool) (j : ℤ) : Measurable (fun w => dx w b j) :=
    (measurable_of_countable (fun a => if j%2=1 then sign a else -sign a)).comp
      (measurable_pi_apply (b,j))
  have u := altitude_meas true x.1
  have v := altitude_meas false x.2
  have p := dxm true x.1
  have q := dxm false x.2
  have m : MeasurableSet {w : Pattern | x.2%2 = if w (true,x.1) then 0 else 1} :=
    measurableSet_eq_fun measurable_const ((measurable_of_countable (fun b : Bool => if b then (0:ℤ) else 1)).comp (measurable_pi_apply (true,x.1)))
  exact (u.add (v.sub (Measurable.ite m measurable_const q))).sub (measurable_const.max p)

def atHeight (x : Site) (k : ℕ) := {w : Pattern | ∃ s : Finset Site,
  component w x = ↑s ∧ ∃ f : Frame s, height w s x f = (k:ℤ)}
lemma Loop.atHeight_iff (l : Loop w s x) (f : Frame s) (k : ℕ) :
    w ∈ atHeight x k ↔ height w s x f = (k:ℤ) := by
  have u : component w x = ↑s := Set.ext fun z => (l.mem z).symm
  constructor
  · rintro ⟨t,e,g,j⟩
    have := Finset.coe_injective (u.symm.trans e)
    subst t
    unfold height at j ⊢
    rwa [(frame_unique f g).1]
  · exact fun e => ⟨s,u,f,e⟩
lemma height_meas (x : Site) (k : ℕ) : MeasurableSet (atHeight x k) := by
  classical
  let A (s : Finset Site) : Set Pattern := {w | ∃ f : Frame s, height w s x f = (k:ℤ)}
  have e : atHeight x k = ⋃ s : Finset Site, {w | component w x = ↑s} ∩ A s := by
    ext; simp [atHeight,A]
  rw [e]
  refine MeasurableSet.iUnion fun s => (comp_exact _ _).inter ?_
  by_cases h : Nonempty (Frame s)
  · obtain ⟨f⟩ := h
    have t : A s = {w | height w s x f = (k:ℤ)} := by
      ext w
      constructor
      · rintro ⟨g,j⟩
        simp only [mem_ofPred_eq,height,(frame_unique f g).1]; exact j
      · exact fun j => ⟨f,j⟩
    rw [t]
    have a : Measurable (fun w : Pattern => tint w s x) := by
      let F (b : Bool) := shade s (side (if x.1%2=1 then sign b else -sign b) x.1) (foot b x.2)
      exact (measurable_of_countable F).comp (measurable_pi_apply (true,x.1))
    have m := measurableSet_eq_fun a (measurable_const (a:=(0:Bit)))
    have dir : Measurable (fun w => direction w s x) :=
      Measurable.ite m measurable_const measurable_const
    have off : Measurable (fun w => offset w s x) :=
      Measurable.ite m ((level_meas x).neg.sub measurable_const) (level_meas x)
    exact measurableSet_eq_fun ((off.sub (dir.mul (altitude_meas true (f.lo true)))).sub
      (dir.mul (altitude_meas false (f.lo false)))) measurable_const
  · have t : A s = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨f,_⟩ => h ⟨f⟩
    rw [t]; exact MeasurableSet.empty
#print axioms height_meas
end Corner
