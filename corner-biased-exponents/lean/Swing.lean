import LoadCost
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
open Classical in
def swing (w : Pattern) (b : Bool) (l r : ℤ) : ℝ :=
  if h : l ≤ r then
    let d := Finset.Icc l r
    let z : (d ×ˢ d).Nonempty := ⟨(l,r),by simp [d,h]⟩
    (d ×ˢ d).sup' z (fun i => |drift w b i.1 - drift w b i.2|)
  else 0
variable {w : Pattern} {b : Bool} {l r m i j : ℤ}
lemma swing_ge (w : Pattern) (b : Bool) (u : l ≤ i) (v : i ≤ r) (x : l ≤ j) (y : j ≤ r) :
    |drift w b i - drift w b j| ≤ swing w b l r := by
  unfold swing
  rw [dite_eq_left (u.trans v)]
  exact Finset.le_sup' (f:=fun k : ℤ × ℤ => |drift w b k.1-drift w b k.2|)
    (b:=(i,j)) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨u,v⟩,Finset.mem_Icc.mpr ⟨x,y⟩⟩)
lemma swing_pos (w : Pattern) (b : Bool) (l r : ℤ) : 0 ≤ swing w b l r := by
  by_cases t : l ≤ r
  · exact (abs_nonneg _).trans (swing_ge w b le_rfl t t le_rfl)
  · simp [swing,t]
lemma swing_le {C : ℝ} (e : l ≤ r) (k : ∀ i j, l ≤ i → i ≤ r → l ≤ j → j ≤ r →
    |drift w b i - drift w b j| ≤ C) : swing w b l r ≤ C := by
  unfold swing
  rw [dite_eq_left e]
  apply Finset.sup'_le
  intro z h
  simp only [Finset.mem_product,Finset.mem_Icc] at h
  exact k _ _ h.1.1 h.1.2 h.2.1 h.2.2
lemma split_swing (w : Pattern) (b : Bool) (u : l ≤ m) (v : m ≤ r) :
    swing w b l r ≤ swing w b l m + swing w b m r := by
  apply swing_le (u.trans v)
  intro i j il ir jl jr
  rcases le_total i m with a|a <;> rcases le_total j m with c|c
  · exact le_add_of_le_of_nonneg (swing_ge w b il a jl c) (swing_pos ..)
  · exact (abs_sub_le _ (drift w b m) _).trans
      (add_le_add (swing_ge w b il a u le_rfl) (swing_ge w b le_rfl v c jr))
  · rw [abs_sub_comm]
    exact (abs_sub_le _ (drift w b m) _).trans
      (add_le_add (swing_ge w b jl c u le_rfl) (swing_ge w b le_rfl v a ir))
  · exact le_add_of_nonneg_of_le (swing_pos ..) (swing_ge w b a ir c jr)
lemma swing_toll (w : Pattern) (b : Bool) {s : ℝ} (hs : 0 ≤ s) (e : l ≤ r) :
    ENNReal.ofReal (Real.exp (s/2*swing w b l r)) ≤ toll b l r s w := by
  have k := Finset.exists_max_image (Finset.Icc l r) (fun i => |drift w b i-drift w b l|)
    ⟨l,Finset.mem_Icc.mpr ⟨le_rfl,e⟩⟩
  obtain ⟨j,hj,t⟩ := k
  have f : swing w b l r ≤ 2*|drift w b j -drift w b l| := by
    apply swing_le e
    intro i k il ir kl kr
    apply le_trans (abs_sub_le _ (drift w b l) _)
    rw [abs_sub_comm (drift w b l),two_mul]
    exact add_le_add (t i (Finset.mem_Icc.mpr ⟨il,ir⟩)) (t k (Finset.mem_Icc.mpr ⟨kl,kr⟩))
  refine le_trans ?_ (toll_ge w b s (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,abs_mul,abs_of_nonneg hs]
  linarith [mul_le_mul_of_nonneg_left f hs]
#print axioms swing_toll
end Corner.Bands

