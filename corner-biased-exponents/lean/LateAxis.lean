import LateDown
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k j h : ℕ} {d a c H : ℤ} {b : Bool} {w : Pattern}
def late (b : Bool) (d H a : ℤ) (k : ℕ) :=
  slow b d H a k ∪ ⋃ n : Fin (k+2), first b d H a n ∩ delayed b d H (a+n) k
lemma late_meas (b : Bool) (d H a : ℤ) (k : ℕ) : MeasurableSet (late b d H a k) :=
  (slow_meas ..).union (MeasurableSet.iUnion fun _ =>
    (first_meas ..).inter ((fall_meas ..).diff (advance_meas ..)))
lemma late_dep (x : 0<H) (b : Bool) (d a : ℤ) (k : ℕ) : depends (late b d H a k) (band b) := by
  intro w v e
  rw [late,mem_union,mem_union,slow_dep b d H a k w v e,mem_iUnion,mem_iUnion]
  exact or_congr Iff.rfl (exists_congr fun n => and_congr
    (first_dep b d H a n w v (fun _ z => e z.1))
    (delayed_dep x b d (a+n) k w v (fun _ z => e z.1)))
lemma long_late (x : 0<H) (z : Exc (walk w d b) a c H) (t : a+2*(k:ℤ)+1<c) :
    w ∈ late b d H a k := by
  by_cases y : w ∈ early b d H a k
  · obtain ⟨n,v⟩ := mem_iUnion.mp y
    have e : w ∈ first b d H a n ∩ fall b d (H+1) (a+n) H := by
      rw [←first_fall x]; exact ⟨v,c,z⟩
    refine Or.inr (mem_iUnion.mpr ⟨n,v,e.2,?_⟩)
    intro g
    obtain ⟨i,u,r,l,_⟩ := (adv_desc x).mp g
    have := v.1
    have := first_pos x v
    have := z.2.2.1 i (by omega) (by omega)
    omega
  exact Or.inl ⟨⟨c,z⟩,y⟩
lemma late_bound (v : WideEnough p q M) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1)
    (u : 0<h) (r : M*h^2*j ≤ k) :
    (law p q).real (late b d h a k) ≤ 2*(1/2:ℝ)^j * (law p q).real (excursionEvent b d h a) := by
  have x : (0:ℤ)<h := by omega
  let D (n : Fin (k+2)) := first b d h a n
  let E := excursionEvent b d h a
  let A (n : Fin (k+2)) := D n ∩ delayed b d h (a+n) k
  have est (n : Fin (k+2)) : (law p q).real (A n) ≤ (1/2:ℝ)^j*(law p q).real (D n ∩ E) := by
    have dis : Disjoint (pastLines b (a+n)) (futureLines b (a+n)) :=
      Set.disjoint_left.mpr fun _ s t => t.2.not_ge s.2
    unfold A D E
    rw [first_fall x,disjoint_factor p q (first_meas ..) (show MeasurableSet (delayed b d h (a+n) k) from (fall_meas ..).diff (advance_meas ..))
      (first_dep b d h a n) (delayed_dep x b d (a+n) k) dis,
      disjoint_factor p q (first_meas ..) (fall_meas ..) (first_dep b d h a n) (fall_dep b d (h+1) (a+n) h) dis,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (late_down v b _ hd u r) measureReal_nonneg
  have y := (event_sum p q (E:=fun n => D n ∩ E)
    (fun _ => (first_meas ..).inter (excursion_meas ..))
    (fun _ _ ne => disjoint_left.mpr fun _ i l => ne (Fin.ext (first_unique x i.1 l.1)))).tsum_eq
  rw [tsum_fintype,←iUnion_inter] at y
  have g := (measureReal_iUnion_fintype_le (μ:=law p q) A).trans (Finset.sum_le_sum fun n _ => est n)
  rw [←Finset.mul_sum,y] at g
  have t := g.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by positivity))
  have z := measureReal_union_le (μ:=law p q) (slow b d h a k) (⋃ n, A n)
  change (law p q).real (late b d h a k) ≤ _ at z
  unfold E at t
  linarith only [z,t,late_up v b a hd u r]
end Corner.Duration
