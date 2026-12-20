import WalkLaw
open Set MeasureTheory
noncomputable section
namespace Corner
variable {p q : Bias} {s : Pins} {d i H a : ℤ} {b : Bool}
def choice (b : Bool) (a : ℤ) (D : Bool → Set Pattern) :=
  {w : Pattern | w ∈ D (w (b,a+1))}
lemma branch_mass (p q : Bias) (hs : ahead s b a) (D : Bool → Set Pattern)
    (hm : ∀ v, MeasurableSet (D v)) (F : Bool → ℝ)
    (v : ∀ u, (law p q).real (D u ∩ (s.add (b,a+1) u).area) =
      F u * (law p q).real (s.add (b,a+1) u).area) :
    (law p q).real (choice b a D ∩ s.area) =
      (marginal p q b * F true + (1-marginal p q b)*F false) * (law p q).real s.area := by
  have h := hs (a+1) (by omega)
  let E (u : Bool) := D u ∩ (s.add (b,a+1) u).area
  have e : choice b a D ∩ s.area = E true ∪ E false := by
    ext w
    simp only [choice,E,mem_inter_iff,mem_union,mem_ofPred_eq,Pins.split h]
    cases w (b,a+1) <;> simp
  have k : Disjoint (E true) (E false) := by
    apply Set.disjoint_left.mpr
    intro w g m
    have j := ((Pins.split h true w).mp g.2).2
    have l := ((Pins.split h false w).mp m.2).2
    rw [j] at l
    contradiction
  rw [e,measureReal_union k ((hm false).inter (Pins.meas _)),v true,v false,
      Pins.mass_add p q h,Pins.mass_add p q h]
  simp only [ite_true,Bool.false_eq_true,ite_false,biasAt,marginal]; split <;> ring
lemma still_ahead (hs : ahead s b a) (v : Bool) : ahead (s.add (b,a+1) v) b (a+1) := by
  intro j hj t
  rcases Finset.mem_insert.mp t with e|e
  · have := congrArg Prod.snd e; simp only at this; omega
  · exact hs j (by omega) e
lemma advance_mass (p q : Bias) (hd : d = 1 ∨ d = -1) (H : ℤ)
    (t : ℕ) (hs : ahead s b a) (i : ℤ) :
    (law p q).real (advance b d H t a i ∩ s.area) =
      success (effective p q b d (a-i)) H t i * (law p q).real s.area := by
  induction t generalizing s a i with
  | zero =>
    rw [advance,success]
    by_cases e : H ≤ i <;> simp [e]
  | succ t ih =>
    rw [advance,success]
    split_ifs
    · simp
    · simp
    rw [←gain_update hd]
    apply branch_mass p q hs (fun v => advance b d H t (a+1) (i+gain d a v))
      (fun _ => advance_meas ..) (fun v => success (effective p q b d (a-i)) H t (i+gain d a v))
    intro v
    have eq : effective p q b d (a+1-(i+gain d a v)) = effective p q b d (a-i) := by
      have := gain_cases hd a v
      unfold effective
      rw [show (a+1-(i+gain d a v))%2 = (a-i)%2 by omega]
    rw [ih (still_ahead hs v),eq]
#print axioms advance_mass
end Corner
