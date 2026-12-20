import FourthPower
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma quartic_step {x : ℝ} (u : 0<x) :
    1/(x+1)^4 ≤ 1/x^3 - 1/(x+1)^3 := by
  field_simp
  ring_nf
  linarith [sq_nonneg x,show 0 ≤ x^3 by positivity]
lemma quartic_sum {L : ℕ} (u : 0<L) {C : ℝ} (v : 0<C) (p q : Bias)
    (F : ℕ → Set Pattern)
    (h : ∀ i, (law p q).real (F i) * ((L:ℝ)+↑(i+1))^4 ≤ C) :
    (law p q).real (⋃ i, F i) * (L:ℝ)^3 ≤ C := by
  let A (N : ℕ) := ⋃ i ∈ Finset.range N, F i
  have m : Monotone A := by
    intro i j z w g
    obtain ⟨l,b,a⟩ := mem_iUnion₂.mp g
    exact mem_iUnion₂.mpr ⟨l,Finset.range_mono z b,a⟩
  have e : (⋃ i, F i) = ⋃ n, A n := by
    ext w
    simp only [A,mem_iUnion,Finset.mem_range]
    exact ⟨fun ⟨i,t⟩ => ⟨i+1,i,by omega,t⟩,fun ⟨_,i,_,t⟩ => ⟨i,t⟩⟩
  rw [e]
  have t : Tendsto (fun n => (law p q).real (A n)) atTop (nhds ((law p q).real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop m)
  apply le_of_tendsto (t.mul_const _) (Eventually.of_forall _)
  intro n
  let f (i : ℕ) := C*(1/((L:ℝ)+i)^3)
  have b (i : ℕ) : (law p q).real (F i) ≤ f i - f (i+1) := by
    have y := (le_div_iff₀ (by positivity)).mpr (h i)
    unfold f
    rw [←mul_sub]
    push_cast at y ⊢
    rw [←add_assoc] at y ⊢
    exact y.trans (by simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left (quartic_step (show 0<(L:ℝ)+i by positivity)) v.le)
  have w := (measureReal_biUnion_finset_le (μ:=law p q) (Finset.range n) F).trans
    (Finset.sum_le_sum fun i _ => b i)
  rw [Finset.sum_range_sub'] at w
  apply (le_div_iff₀ (by positivity)).mp
  exact (w.trans (sub_le_self _ (show 0 ≤ f n by unfold f; positivity))).trans_eq
    (by simp [f,div_eq_mul_inv])
end Corner.Duration
