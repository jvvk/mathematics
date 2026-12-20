import HeightLaw
open MeasureTheory Set Filter
open scoped Function ENNReal
noncomputable section
namespace Corner
variable {w : Pattern} {x : Site} {p q : Bias}
lemma height_partition {k : ℕ} (u : w ∈ atHeight x k) :
    (component w x).Finite ∧ 0 < k ∧ ∀ j, w ∈ atHeight x j → j = k := by
  have fin : (component w x).Finite := by
    obtain ⟨s,e,_⟩ := u
    rw [e]; exact s.finite_toSet
  have l := loop_of_finite fin
  obtain ⟨f⟩ := l.frame
  have t := (l.atHeight_iff f k).mp u
  have g := (l.pair f).2.2.1
  refine ⟨fin,by omega,?_⟩
  intro j hj
  have := (l.atHeight_iff f j).mp hj
  omega
lemma atHeight_cover (x : Site) : (⋃ k, atHeight x k) = {w | (component w x).Finite} := by
  ext w
  rw [mem_iUnion]
  constructor
  · rintro ⟨k,h⟩; exact (height_partition h).1
  · intro h
    have l := loop_of_finite (show (component w x).Finite from h)
    obtain ⟨f⟩ := l.frame
    have g := (l.pair f).2.2.1
    exact ⟨_,(l.atHeight_iff f (height w _ x f).toNat).mpr (by omega)⟩
def pop (p q : Bias) (k : ℕ) := 4 * (law p q).real (atHeight origin k)
lemma pop_nonneg (p q : Bias) (k : ℕ) : 0 ≤ pop p q k :=
  mul_nonneg (by norm_num) measureReal_nonneg
theorem pop_total (p q : Bias) : HasSum (pop p q) 4 := by
  have dis : Pairwise (Disjoint on atHeight origin) := by
    intro k j e
    exact Set.disjoint_left.mpr fun _ a b => e ((height_partition b).2.2 k a)
  have z : law p q (⋃ k, atHeight origin k) = 1 := by
    rw [atHeight_cover]
    exact le_antisymm prob_le_one (by
      rw [←finite_loops p q]; exact measure_mono fun w hw => hw origin)
  rw [measure_iUnion dis (height_meas origin)] at z
  have eq := ENNReal.hasSum_toReal (ne_of_eq_of_ne z ENNReal.one_ne_top)
  rw [←ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _),z,ENNReal.toReal_one] at eq
  simpa only [mul_one] using! eq.mul_left (4:ℝ)
lemma pop_bound (p q : Bias) (n : ℕ) : ∑ i ∈ Finset.range n, pop p q i ≤ 4 :=
  ((pop_total p q).summable.sum_le_tsum (Finset.range n) (fun i _ => pop_nonneg p q i)).trans_eq (pop_total p q).tsum_eq
theorem height_scale_of_estimate
    (est : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |defect (pop p q) n| ≤
      C*(massSum (pop p q) n + budget (pop p q) n/n))
    (geom : ¬surfaceOrder (pop p q)) :
    Scale (pop p q) (-(1+alpha)) (fun _ => True) :=
  height_exponent ⟨pop_nonneg p q,pop_bound p q,est⟩ geom
#print axioms pop_total
#print axioms height_scale_of_estimate
end Corner
