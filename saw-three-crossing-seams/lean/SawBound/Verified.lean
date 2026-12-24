import SawBound.TransportBounds
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound

variable (one : SingleCuts) (three : TripleCuts) (h : ComputedFacts)
include one three h

theorem starts_exact (i : ℕ) (hi : i ∈ Ico 7 18) : vVal X i = V X i := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  funext p
  exact recover_seam one three h.finite none p 7 i i (by simp)
    ⟨by omega,by omega,by simp⟩ le_rfl

theorem kernels_exact (i : ℕ) (hi : i ∈ Ico 1 11) : kVal X i = K X i := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  funext p q
  exact recover_seam one three h.finite (some p) q 1 i i (by simp)
    ⟨ha,by omega,fun _ _ => by omega⟩ le_rfl

omit three in
theorem finish_exact (i : ℕ) (hi : i ≤ 17) : rVal X i = R X i := by
  funext p
  apply sum_congr rfl
  intro n hn
  have := mem_range.mp hn
  exact recover_t one h.finite (l := some p) (r := none) (d := n+18-i)
    ⟨by omega, by omega, by simp⟩

omit one three
open Pack

theorem ComputedFacts.starts : StartCounts := by
  intro d hd
  have hd' := (mem_Ico.mp hd).2
  rw [starts_exact singleCuts seamCuts h d hd,finish_exact singleCuts h d (by omega)]
  exact h.pay (mem_range.mpr (by omega)) (h.sourceVec hd) (by omega)
    (starts_ok d hd).2.1 (starts_ok d hd).2.2

theorem ComputedFacts.distances : DistanceCounts u := by
  intro d hd
  have hd' := (mem_Ico.mp hd).2
  rw [kernels_exact singleCuts seamCuts h d hd,finish_exact singleCuts h d (by omega)]
  exact h.pay (mem_range.mpr (by omega)) (h.kernelVec hd) (by omega)
    (distances_ok d hd).2.1 (distances_ok d hd).2.2

omit h in
theorem vector_sum {s : Finset ℕ} {f : ℕ → ℕ} (hs : s.card ≤ 17)
    (hf : ∀ i ∈ s, f i ∈ range 22) (g : Gap) :
    unit (entry (∑ i ∈ s, (vec (f i)).lo) g) = ∑ i ∈ s, unit (entry (vec (f i)).lo g) := by
  have e := (products (a := fun _ => 1) (v := fun i => (vec (f i)).lo) hs
    (fun _ _ => (by decide : 1 < cap64))
    (fun i hi => (ok_small (vec_ok _ (hf i hi))).1) _ (idx_lt g)).1
  simp only [one_mul] at e
  simp only [entry,e,unit_sum]

theorem ComputedFacts.components : ComponentCounts u v y := by
  refine ⟨component_digits,?_,?_⟩
  · intro p
    unfold v
    rw [sums_ok.1,vector_sum (f := fun i => i+4) (by decide)
      (by intro i hi; simp only [mem_Ico,mem_range] at hi ⊢; omega)]
    refine sum_le_sum fun i hi => ?_
    rw [starts_exact singleCuts seamCuts h i hi]
    exact (h.sourceVec hi p).1
  · intro p
    unfold y
    rw [sums_ok.2.1,vector_sum (f := fun i => i) (by decide)
      (by intro i hi; simp only [mem_Ico,mem_range] at hi ⊢; omega)]
    simp only [act,mul_sum]
    rw [sum_comm (s := (univ : Finset Port))]
    refine sum_le_sum fun i hi => ?_
    rw [kernels_exact singleCuts seamCuts h i hi]
    exact (h.kernelVec hi p).1
end SawBound

namespace SawBound.Pack
-- This is a check of the specific integers, independent of all strip claims.
theorem exact_slack : IsLeast
    (Set.range (fun g : Gap => S*v g + factor*y g - factor*u g)) 39981395150000 := by
  constructor
  · exact ⟨(42,18),by decide +kernel⟩
  · rintro _ ⟨g,rfl⟩
    have h := (component_digits g).2.2
    dsimp only
    omega

theorem factor_maximal : IsGreatest
    {f : ℕ | ∀ g : Gap, f*u g < S*v g + f*y g} factor := by
  constructor
  · intro g
    have h := (component_digits g).2.2
    omega
  · intro f hf
    by_contra! e
    let g : Gap := (42,18)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show factor+1 ≤ f by omega)
    have a : S*v g + (factor+1)*y g ≤ (factor+1)*u g := tight.2
    have b := Nat.mul_le_mul_left k (show y (42,18) ≤ u (42,18) by decide +kernel)
    have c := hf g
    change k*y g ≤ k*u g at b
    rw [hk,add_mul (factor+1) k,add_mul (factor+1) k] at c
    omega

theorem parameters :
    7006564951765643774 = (10^6*2^64 : ℕ)/2632780 ∧
    7006564951765643774*2632780 < (10^6*2^64 : ℕ) ∧ 0 < factor := by decide
end SawBound.Pack
