import BinSum
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def highSet (k H : ℕ) := {h : ℕ | k < H*h^2}
variable {p q : Bias} {o : Mark} {k H n m : ℕ} {s C : ℝ}
lemma back_cell (a : m ≤ n) (t : Odd n) (b : 100*H ≤ k) {D : ℕ} (u : n ≤ D*k) :
    Real.exp (-(256*((D:ℝ)*H))) * (law p q).real (cells o m (highSet k H)) ≤
      4 * mass p q o n := by
  by_cases e : (cells o m (highSet k H)).Nonempty
  · obtain ⟨w,z⟩ := e
    obtain ⟨h,_,v⟩ := cell_mem.mp z
    have r := (Nat.odd_iff.mp (record_valid v).1).trans (Nat.odd_iff.mp t).symm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (measureReal_mono (show cells o n (highSet k H) ⊆ cells o n univ from ?_) (measure_ne_top _ _))
      (by norm_num : (0:ℝ)≤4))
    · apply cells_forward p q o a r (by positivity)
      intro i x
      change k < H*i^2 at x
      right
      refine ⟨?_,?_⟩
      · by_contra! g
        have : i^2 ≤ 100 := by nlinarith
        nlinarith [Nat.mul_le_mul_left H this]
      · have q : (n:ℝ) ≤ (D:ℝ)*H*i^2 := by
          exact_mod_cast (show n ≤ D*H*i^2 by rw [mul_assoc]; exact u.trans (Nat.mul_le_mul_left D x.le))
        exact (sub_le_self _ (by positivity)).trans q
    · intro w z
      obtain ⟨i,_,v⟩ := cell_mem.mp z
      exact cell_mem.mpr ⟨i,mem_univ _,v⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp e,measureReal_empty,mul_zero]
    exact mul_nonneg (by norm_num) measureReal_nonneg
lemma back_sum (p q : Bias) (o : Mark) (t : Odd n) (b : 100*H ≤ k) {D : ℕ}
    (u : n ≤ D*k) (pk : 0<k) :
    Real.exp (-(256*((D:ℝ)*H))) * (law p q).real
      (⋃ m ∈ Finset.range (n+1), cells o m (highSet k H)) ≤
      4*((D:ℝ)+1)*k*mass p q o n := by
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _)
    (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun m e => back_cell (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp e)) t b (p:=p) (q:=q) (o:=o) u)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h : ((↑(n+1):ℝ)) ≤ ((D:ℝ)+1)*k := by
    exact_mod_cast (show n+1 ≤ (D+1)*k by rw [add_mul,one_mul]; omega)
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ mass p q o n from measureReal_nonneg)]
end Corner.Duration
