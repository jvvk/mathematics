import ReverseSum
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {o : Mark} {k M n J R : ℕ} {s C c : ℝ}
lemma bulk (d : DecayAt p q o s C M k) (l : c ≤ (law p q).real (beyond o (16*k) univ) * (k:ℝ)^s)
    (a : C*(1/2:ℝ)^J ≤ c/4)
    (e : DecayAt p q o s C M (R^2*k)) (r : C ≤ c/4 * ((R:ℝ)^2)^s)
    (pr : 0<R) (u : 16*(R^2*k) ≤ n) :
    c/2 ≤ (law p q).real (⋃ m ∈ Finset.range (n+1), cells o m (highSet k (M*J))) * (k:ℝ)^s := by
  let S := ⋃ m ∈ Finset.range (n+1), cells o m (highSet k (M*J))
  have sub : beyond o (16*k) univ ⊆ beyond o (16*k) (narrow k M J) ∪
      beyond o (16*(R^2*k)) univ ∪ S := by
    rintro w ⟨m,v,b⟩
    by_cases g : n < m
    · exact Or.inl (Or.inr ⟨m,u.trans_lt g,b⟩)
    obtain ⟨h,_,x⟩ := cell_mem.mp b
    by_cases i : M*h^2*J ≤ k
    · exact Or.inl (Or.inl ⟨m,v,cell_mem.mpr ⟨h,⟨(record_valid x).2,i⟩,x⟩⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr (by omega),cell_mem.mpr
      ⟨h,show k<M*J*h^2 by linarith,x⟩⟩)
  have b := ((measureReal_mono sub (measure_ne_top (law p q) _)).trans
    (measureReal_union_le _ _)).trans (add_le_add_left (measureReal_union_le _ _) _)
  have g := e.total.trans r
  rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity)] at g
  have y : (law p q).real (beyond o (16*(R^2*k)) univ) * (k:ℝ)^s ≤ c/4 := by
    apply le_of_mul_le_mul_right _ (show 0 < ((R:ℝ)^2)^s by positivity)
    linarith only [g]
  unfold S at b
  linarith only [l,(d J).trans a,y,mul_le_mul_of_nonneg_right b (show 0 ≤ (k:ℝ)^s by positivity)]
lemma square_pick {B n : ℕ} (b : 0<B) (u : B ≤ n) :
    B*(n/B).sqrt^2 ≤ n ∧ n ≤ 4*B*(n/B).sqrt^2 := by
  let L := (n/B).sqrt
  have h : 1 ≤ L := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le b).mpr (by simpa))
  have k : n/B < 4*L^2 := by nlinarith [show n/B < (L+1)*(L+1) from Nat.lt_succ_sqrt _]
  constructor
  · rw [mul_comm,sq]
    exact (Nat.le_div_iff_mul_le b).mp (Nat.sqrt_le _)
  · exact ((Nat.div_lt_iff_lt_mul b).mp k).le.trans_eq (by unfold L; ring)
end Corner.Duration
