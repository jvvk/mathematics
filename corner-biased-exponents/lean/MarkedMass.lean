import InverseGrid
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
def pointProb (p q : Bias) (b : Bool) (d : ℤ) (h : ℕ) (a r i : ℤ) :=
  if 0 < i ∧ a<r then (law p q).real (mark b d h a r i) else 0
lemma point_pos (p q : Bias) (b : Bool) (d : ℤ) (h : ℕ) (a r i : ℤ) :
    0 ≤ pointProb p q b d h a r i := by
  unfold pointProb; split; exact measureReal_nonneg; exact le_rfl
lemma point_sum (p q : Bias) (b : Bool) (a : ℤ) {d : ℤ} (hd : d=1 ∨ d= -1)
    {h i : ℕ} (hu : i ≤ h) :
    HasSum (fun r => pointProb p q b d h a r i)
      (excursionMass (effective p q b d a) h * visit (effective p q b d a) h i) := by
  by_cases hi : 0 < i
  · have inj : Function.Injective (fun n : ℕ => a+(n:ℤ)) := by intro n m; dsimp; omega
    refine (inj.hasSum_iff ?_).mp ?_
    · intro j hj
      have t : ¬a < j := fun u => hj ⟨(j-a).toNat,by dsimp; omega⟩
      simp [pointProb,t]
    refine (visit_mass p q b a hd hi hu).congr_fun ?_
    intro n
    simp only [Function.comp_apply,pointProb]
    split
    · rfl
    next e =>
      have f : mark b d h a (a+n) i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        have z := hw.1
        rw [show a+n=a by omega] at z
        omega
      simp [f]
  · simp [pointProb,show i=0 by omega]
def pointPair (p q : Bias) (d : ℤ) (h : ℕ) (a r i : Bounds) :=
  pointProb p q true d h (a true) (r true) (i true) *
  pointProb p q false d h (a false) (r false) (i false)
lemma pair_pos (p q : Bias) (d : ℤ) (h : ℕ) (a r i : Bounds) :
    0 ≤ pointPair p q d h a r i := mul_nonneg (point_pos ..) (point_pos ..)
lemma point_parity (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1)
    {h : ℕ} {a r i : ℤ} (u : pointProb p q b d h a r i ≠ 0) :
    (r-a)%2 = i%2 := by
  by_contra e
  have z : mark b d h a r i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have := hw.1
    have := walk_parity hd w b r
    have := walk_parity hd w b a
    omega
  simp [pointProb,z] at u
def eligible (a r i : Bounds) := ∀ b, 0 < i b ∧ a b<r b
instance (a r i : Bounds) : Decidable (eligible a r i) := by unfold eligible; infer_instance
def piece (d : ℤ) (h : ℕ) (a : Bounds) (z : Cell) (r : Bounds) :=
  let A := phaseAt d a
  let i := rises A h z
  if eligible a r i then markLen d h a (signed d A h z) z.1 r i else 0
lemma piece_mean (p q : Bias) {d : ℤ} {h : ℕ} {a : Bounds} {z : Cell}
    (hd : d=1 ∨ d= -1) (g : compatible d a h) (v : valid (phaseAt d a) h z) (r : Bounds) :
    Mean p q (piece d h a z r)
      (W p q z.2.1 z.1 * pointPair p q d h a r (rises (phaseAt d a) h z)) := by
  let A := phaseAt d a
  let i := rises A h z
  let e := signed d A h z
  have he : e=1 ∨ e= -1 := sign_good hd
  change Mean p q (if eligible a r i then markLen d h a e z.1 r i else 0)
    (W p q z.2.1 z.1 * pointPair p q d h a r i)
  by_cases k : eligible a r i
  · have u := allowed v (fun b => by have t : 0 < (axisI A h z b : ℤ) := (k b).1; exact_mod_cast t) d
    have l := weighted_erasure p q he u (fun b => (k b).2)
    have j : pointPair p q d h a r i = markProd p q d h a r i := by
      simp only [pointPair,pointProb,ite_eq_left (k _),markProd]
    rw [ite_eq_left k]
    by_cases t : pointPair p q d h a r i = 0
    · rw [←j,t,mul_zero] at l
      rw [t,mul_zero]; exact l
    · have b : parityRise a r i := by
        unfold pointPair at t
        intro b
        cases b
        · exact point_parity p q false hd (right_ne_zero_of_mul t)
        · exact point_parity p q true hd (left_ne_zero_of_mul t)
      rw [←j,weight_at p q he (compat_child hd g u b),cell_phase hd v b] at l
      exact l
  · have t : pointPair p q d h a r i = 0 := by
      unfold eligible at k
      push Not at k
      obtain ⟨b,y⟩ := k
      have : ¬ (0 < i b ∧ a b < r b) := by omega
      cases b <;> simp [pointPair,pointProb,this]
    rw [ite_eq_right k,t,mul_zero]
    exact ⟨measurable_zero,by simp⟩
#print axioms piece_mean
end Corner.Mesh

