import TrafficBox
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def ticket (n : ℕ) (y r : Site) : Pattern → ℝ :=
  (traffic n (y+r) y).indicator (fun w => ((size w (y+r):ℝ)⁻¹))
lemma ticket_unit (n : ℕ) (y : Site) (w : Pattern) :
    ∑ r ∈ offsets n, ticket n y r w = (cells (some (baseAt y)) n univ).indicator 1 w := by
  classical
  by_cases z : w ∈ cells (some (baseAt y)) n univ
  · rw [indicator_of_mem z,Pi.one_apply]
    obtain ⟨h,_,d,a,c,g,⟨u,s,⟨⟨x,l⟩,f,rfl,rfl⟩,_⟩,t⟩ := cell_mem.mp z
    have v := traffic_loop l f (u _ rfl) t
    have e (r : Site) (k : y+r ∈ s) : ticket n y r w = (s.card:ℝ)⁻¹ := by
      rw [ticket,indicator_of_mem ((v _).mpr k),size,show component w (y+r)=↑s from
        Set.ext fun i => ((l.change_base k).mem i).symm,Set.ncard_coe_finset]
    have a : (∑ r ∈ offsets n, ticket n y r w) =
        ∑ r ∈ (offsets n).filter (fun r => y+r ∈ s), ticket n y r w := by
      symm
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro r b m
      exact indicator_of_notMem (fun h => m (Finset.mem_filter.mpr ⟨b,(v _).mp h⟩)) _
    rw [a]
    have p : 0 < s.card := Finset.card_pos.mpr ⟨x,(l.mem _).mpr (self ..)⟩
    have b : (∑ _i ∈ s, (s.card:ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
    refine Eq.trans ?_ b
    apply Finset.sum_bij (fun r _ => y+r)
    · exact fun _ b => (Finset.mem_filter.mp b).2
    · exact fun _ _ _ _ g => add_left_cancel g
    · intro i hi
      exact ⟨i-y,Finset.mem_filter.mpr ⟨traffic_offset ((v i).mpr hi),by simpa⟩,by simp⟩
    · exact fun _ b => e _ (Finset.mem_filter.mp b).2
  · rw [indicator_of_notMem z]
    exact Finset.sum_eq_zero fun _ _ => indicator_of_notMem (fun t => z (traffic_cell t)) _
end Corner.Duration
