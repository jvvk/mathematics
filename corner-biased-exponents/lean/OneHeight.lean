import PairTail
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k j h : ℕ}
lemma one_height (v : WideEnough p q M) (a : Bounds) (u : 0<h) (r : M*h^2*j ≤ k) :
    (law p q).real (beyond (some a) (16*k) {h}) * (h:ℝ)^4 ≤ 2048*(1/2:ℝ)^j := by
  let F (z : Bool × Bool) := stripe (if z.1 then 1 else -1) a k h z.2
  have sub : beyond (some a) (16*k) {h} ⊆ ⋃ z, F z := by
    rintro w ⟨n,b,t⟩
    obtain ⟨i,e,d,A,c,g,m,rfl⟩ := cell_mem.mp t
    obtain rfl : i=h := e
    obtain rfl := m.1 a rfl
    have s : ∃ l : Bool, d=if l then 1 else -1 := by
      rcases g.1 with f|f
      · exact ⟨true,f⟩
      · exact ⟨false,f⟩
    obtain ⟨l,rfl⟩ := s
    obtain ⟨y,z⟩ : ∃ y, A y+2*(k:ℤ)+1<c y := by
      unfold diam at b
      rcases lt_max_iff.mp b with x|x
      · exact ⟨true,by omega⟩
      · exact ⟨false,by omega⟩
    exact mem_iUnion.mpr ⟨(l,y),long_late (by omega) (g.2.2.2 y) z,_,g.2.2.2 (!y)⟩
  have z := mul_le_mul_of_nonneg_right ((measureReal_mono sub (measure_ne_top (law p q) _)).trans
    (measureReal_iUnion_fintype_le _)) (show 0 ≤ (h:ℝ)^4 by positivity)
  rw [Finset.sum_mul] at z
  apply le_trans z
  apply le_trans (Finset.sum_le_sum (g:=fun _ => 512*(1/2:ℝ)^j)
    (fun i _ => stripe_bound v i.2 a (d:=if i.1 then 1 else -1) (by split <;> simp) u r))
  rw [Finset.sum_const,nsmul_eq_mul]
  norm_num
  linarith
end Corner.Duration
