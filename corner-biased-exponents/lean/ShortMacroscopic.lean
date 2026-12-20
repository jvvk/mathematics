import Selection
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Corner.Duration
open Mesh
def short (n K : ℕ) (z : Fin (n^2) × Fin (n^2)) :=
  selected n z ∩ {w | outerLen 1 (startAt z) (tall n) w < (↑(K*n^2) : ℝ≥0∞)}
lemma short_meas (n K : ℕ) (z : Fin (n^2) × Fin (n^2)) : MeasurableSet (short n K z) :=
  (selected_meas n z).inter (measurableSet_lt (outer_meas ..) measurable_const)
lemma price (p q : Bias) (n K : ℕ) (z : Fin (n^2) × Fin (n^2)) :
    ((law p q).real (selected n z) - (law p q).real (short n K z)) * (K*n^2:ℕ) ≤ pop p q (tall n) := by
  let D := selected n z \ short n K z
  have m : MeasurableSet D := (selected_meas n z).diff (short_meas n K z)
  have b : countMark D (K*n^2) ≤ outerLen 1 (startAt z) (tall n) := by
    intro w
    by_cases e : w ∈ D
    · rw [countMark,indicator_of_mem e]
      exact le_of_not_gt fun u => e.2 ⟨e.1,u⟩
    · rw [countMark,indicator_of_notMem e]; exact bot_le
  have t := lintegral_mono (μ:=law p q) b
  have hd : (1:ℤ)=1 ∨ (1:ℤ)= -1 := Or.inl rfl
  rw [(mark_mean p q m _).2,(outer_mean p q hd _ _).2,weight_at p q hd (compatible_start z)] at t
  have l := (ENNReal.ofReal_le_ofReal_iff (W_nonneg ..)).mp t
  rw [←measureReal_sdiff (show short n K z ⊆ selected n z from inter_subset_left) (short_meas ..)]
  refine l.trans ?_
  rw [←vertex_law,totalW]
  exact Finset.single_le_sum (fun i _ => W_nonneg p q i _) (Finset.mem_univ _)
def existsShort (n K : ℕ) := ⋃ z, short n K z
lemma size_cost (p q : Bias) {n : ℕ} (hn : 0<n) (K : ℕ) :
    (retain p * retain q - (law p q).real (existsShort n K)) * K ≤ (n:ℝ)^2 * pop p q (tall n) := by
  have t := event_sum p q (selected_meas n) (fun _ _ e =>
    Set.disjoint_left.mpr fun _ a b => e (unique_selected hn a b))
  have u := event_sum p q (short_meas n K) (fun _ _ e =>
    Set.disjoint_left.mpr fun _ a b => e (unique_selected hn a.1 b.1))
  have a := t.tsum_eq
  have b := u.tsum_eq
  rw [tsum_fintype] at a b
  have s := Finset.sum_le_sum (s:=Finset.univ) fun z _ => price p q n K z
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,a,b,
    Finset.sum_const,nsmul_eq_mul] at s
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at s
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : (0:ℝ)<n) 2)
  unfold existsShort
  linear_combination s + ((n:ℝ)^2*K) * selected_lower p q hn
theorem macroscopic (p q : Bias) (g : surfaceOrder (pop p q)) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, retain p * retain q / 2 ≤ (law p q).real (existsShort n K) := by
  obtain ⟨B,hB,v⟩ := g
  have u : 0 < retain p * retain q := mul_pos (retain_pos p) (retain_pos q)
  obtain ⟨K,hK⟩ := exists_nat_gt (B / (retain p * retain q))
  have k : 0 < (K:ℝ) := lt_trans (div_pos hB u) hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp v
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n t hn
  have l := size_cost p q hn K
  have b := hN (tall n) (by unfold tall; omega)
  rw [show (tall n : ℝ)=16*n by simp [tall]] at b
  apply le_of_mul_le_mul_right _ k
  linarith [(div_lt_iff₀ u).mp hK]
#print axioms macroscopic
end Corner.Duration

