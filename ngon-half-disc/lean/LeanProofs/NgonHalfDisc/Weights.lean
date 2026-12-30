import LeanProofs.NgonHalfDisc.AllOrders
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Series

lemma word_le {k h : ℕ} {y : Vec k} (hy : y ∈ simplex k) (e : Fin h → ℕ) :
    word e k y ≤ S ((∑ i, e i)+1) y := by
  induction h with
  | zero => simp [word,S,X_sum]
  | succ h ih =>
    rw [word,Fin.prod_univ_succ,Fin.sum_univ_succ]
    exact (mul_le_mul_of_nonneg_left (ih (fun i => e i.succ)) (S_nonneg hy _)).trans
      (S_mul_le hy _ _)

theorem weight_order (k h : ℕ) (j : Fin h → ℕ) (d : ℕ) (hd : ∑ i, j i = d) :
    avg (word (fun i => 2*j i)) k ≤ (2*d+1).factorial / M k^(2*d) := by
  have h₁ := integral_mono_ae ((word_poly (fun i => 2*j i)).integrable k)
    (int_S (2*d+1) k) (ae_simplex.mono fun y hy => by
      simpa only [← Finset.mul_sum,hd] using word_le hy (fun i => 2*j i))
  rw [moment_formula] at h₁
  exact h₁.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos (M_pos k) _)
    (den_ge (M_pos k) _))

-- Coefficients of the weight parameter in equation (3). The letters a through e
-- stand for S₃ through S₁₁. The arguments A through E denote the five weights.
def equations (w a b c d e A B C D E : ℝ) :=
  A = w/12*a ∧
  B = w/12*(a*3*A)-w^2/240*b ∧
  C = w/12*(A^3+a*(3*B+3*A^2))-w^2/240*b*5*A+w^3/10080*c ∧
  D = w/12*(3*A^2*B+a*(3*C+6*A*B+A^3))-w^2/240*b*(5*B+10*A^2)+
    w^3/10080*c*7*A-w^4/725760*d ∧
  E = w/12*(3*A^2*C+3*A*B^2+a*(3*D+6*A*C+3*B^2+3*A^2*B))-
    w^2/240*(A^5+b*(5*C+20*A*B+10*A^3))+w^3/10080*c*(7*B+21*A^2)-
    w^4/725760*d*9*A+w^5/79833600*e

theorem unique_weights (w a b c d e A B C D E A' B' C' D' E' : ℝ)
    (h : equations w a b c d e A B C D E) (h' : equations w a b c d e A' B' C' D' E') :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' ∧ E = E' := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h'
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem five_weights (w a b c d e : ℝ) :
    equations w a b c d e
    (a*w/12)
    (a^2*w^2/48 - b*w^2/240)
    (a^3*w^4/20736 + a^3*w^3/144 - a*b*w^3/360 + c*w^3/10080)
    (a^4*w^5/20736 + 55*a^4*w^4/20736 - a^2*b*w^5/138240 - 11*a^2*b*w^4/6912 + a*c*w^4/12096 + b^2*w^4/11520 - d*w^4/725760)
    (a^5*w^7/14929920 + 35*a^5*w^6/995328 + 91*a^5*w^5/82944 - 7*a^3*b*w^6/622080 - 91*a^3*b*w^5/103680 + a^2*c*w^6/5806080 + 13*a^2*c*w^5/241920 + a*b^2*w^6/2764800 + 13*a*b^2*w^5/115200 - a*d*w^5/725760 - b*c*w^5/201600 + e*w^5/79833600)
    := by
  unfold equations
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring
end Ngon.Series
