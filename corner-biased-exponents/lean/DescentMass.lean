import Descent
open Set MeasureTheory Filter
open scoped Topology Function
noncomputable section
namespace Corner
variable {d H i a x : ℤ}
def ruin (p : ℝ) (H i : ℤ) := 1-resistance p i/resistance p H
lemma effective_reflect (p q : Bias) (b : Bool) (hd : d=1 ∨ d= -1)
    (par : (x-i)%2=a%2) (H : ℤ) :
    effective p q b (-d) (x-(H-i)) =
      if H%2=0 then 1-effective p q b d a else effective p q b d a := by
  unfold effective; split_ifs <;> first | omega | ring
lemma res_reflect (p : ℝ) (H i : ℤ) :
    resistance (if H%2=0 then 1-p else p) (H-i) =
      resistance p H - resistance p i := by
  unfold resistance; push_cast; split_ifs <;> first | omega | ring
lemma advance_limit (p q : Bias) (b : Bool) (d H x i : ℤ) (hd : d=1 ∨ d= -1)
    (hh : 0 < H) (hi : 0 ≤ i) (hu : i ≤ H) :
    (law p q).real (⋃ t, advance b d H t x i) =
      resistance (effective p q b d (x-i)) i / resistance (effective p q b d (x-i)) H := by
  have e (t : ℕ) : (law p q).real (advance b d H t x i) =
      success (effective p q b d (x-i)) H t i := by
    simpa [Pins.area,Pins.blank] using advance_mass p q hd H t
      (s:=Pins.blank) (a:=x) (b:=b) (by simp [ahead,Pins.blank]) i
  have m : Monotone (fun t => advance b d H t x i) :=
    monotone_nat_of_le_succ (advance_inc b d H x i)
  have L := tendsto_measure_iUnion_atTop (μ:=law p q) m
  have L' : Tendsto (fun t => (law p q).real (advance b d H t x i)) atTop
      (𝓝 ((law p q).real (⋃ t, advance b d H t x i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp L
  simp only [e] at L'
  exact tendsto_nhds_unique L' (success_limit (effective_ok ..) hh hi hu)
theorem fall_mass (p q : Bias) (b : Bool) (hd : d=1 ∨ d= -1) (hh : 0 < H) (hi : 0 ≤ i)
    (hu : i ≤ H) (par : (x-i)%2=a%2) :
    (law p q).real (fall b d H x i) = ruin (effective p q b d a) H i := by
  rw [fall_union hd hh hi,advance_limit p q _ _ _ _ _ (by omega) hh (by omega) (by omega),
    effective_reflect p q b hd par,res_reflect,ruin]
  have g := res_reflect (effective p q b d a) H 0
  rw [sub_zero,resistance_zero,sub_zero] at g
  rw [g,sub_div,div_self (resistance_pos (effective_ok ..) hh).ne']
lemma fall_hasSum (p q : Bias) (b : Bool) (hd : d=1 ∨ d= -1) (hh : 0 < H) (hi : 0 ≤ i)
    (hu : i ≤ H) (par : (x-i)%2=a%2) :
    HasSum (fun n => (law p q).real (fallAt b d H x i n)) (ruin (effective p q b d a) H i) := by
  have dis : Pairwise (Disjoint on fallAt b d H x i) :=
    fun _ _ e => Set.disjoint_left.mpr fun _ u v => e (fall_time u v)
  have t := measure_iUnion (μ:=law p q) dis (fallAt_meas b d H x i)
  have s := ENNReal.hasSum_toReal (ne_of_eq_of_ne t.symm (measure_ne_top _ _))
  rw [←ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),←t] at s
  rw [←fall_mass p q b hd hh hi hu par]
  exact s
#print axioms fall_hasSum
end Corner
