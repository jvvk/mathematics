import OuterLength
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner
lemma contains_meas (d h : ℤ) (a r t i : Bounds) : MeasurableSet (containsAt d h a r t i) := by
  have z : {w | baseRise w d a r = i} =
      ⋂ b, {w | walk w d b (r b) - walk w d b (a b) = i b} := by
    ext w; simp [funext_iff,baseRise]
  simp only [containsAt,ofPred_and,z,ofPred_forall,ofPred_exists]
  exact (MeasurableSet.iInter fun b => measurableSet_eq_fun
    ((walk_meas b d (r b)).sub (walk_meas b d (a b))) measurable_const).inter
      (MeasurableSet.iInter fun b => MeasurableSet.iUnion fun c =>
        (MeasurableSet.const _).inter (fixed_exc_meas ..))
def markLen (d h : ℤ) (a : Bounds) (e : ℤ) (m : ℕ) (r i : Bounds) (w : Pattern) :=
  ∑' t : Bounds, ∑' s : Finset Site,
    countMark (boxEvent e m r t s ∩ containsAt d h a r t i) s.card w
def markProd (p q : Bias) (d h : ℤ) (a r i : Bounds) :=
  (law p q).real (mark true d h (a true) (r true) (i true)) *
  (law p q).real (mark false d h (a false) (r false) (i false))
lemma markProd_nonneg (p q : Bias) (d h : ℤ) (a r i : Bounds) :
    0 ≤ markProd p q d h a r i := mul_nonneg measureReal_nonneg measureReal_nonneg
lemma mark_integral (p q : Bias) (D : Set Pattern) (hd : MeasurableSet D) (n : ℕ) :
    (∫⁻ w, countMark D n w ∂law p q) = ENNReal.ofReal ((law p q).real D) * n := by
  rw [(mark_mean p q hd n).2, ENNReal.ofReal_mul measureReal_nonneg,ENNReal.ofReal_natCast]
theorem weighted_erasure (p q : Bias) {d h e : ℤ} {m : ℕ} {a r i : Bounds}
    (he : e=1 ∨ e= -1) (g : permitted d h e m i) (l : ∀ b, a b < r b) :
    Mean p q (markLen d h a e m r i) (outerWeight p q e r m * markProd p q d h a r i) := by
  have k (t : Bounds) (s : Finset Site) :=
    (box_meas e m r t s).inter (contains_meas d h a r t i)
  have u (t : Bounds) (s : Finset Site) := (mark_mean p q (k t s) s.card).1
  have v (t : Bounds) (s : Finset Site) := (mark_mean p q (box_meas e m r t s) s.card).1
  refine ⟨Measurable.tsum fun t => Measurable.tsum (u t),?_⟩
  rw [ENNReal.ofReal_mul (show 0 ≤ outerWeight p q e r m from ENNReal.toReal_nonneg),
    ←(outer_mean p q he r m).2]
  unfold markLen outerLen
  rw [lintegral_tsum (fun t => (Measurable.tsum (u t)).aemeasurable),
    lintegral_tsum (fun t => (Measurable.tsum (v t)).aemeasurable),←ENNReal.tsum_mul_right]
  refine tsum_congr fun t => ?_
  rw [lintegral_tsum (fun s => (u t s).aemeasurable),
    lintegral_tsum (fun s => (v t s).aemeasurable),←ENNReal.tsum_mul_right]
  refine tsum_congr fun s => ?_
  rw [mark_integral p q _ (k t s),mark_integral p q _ (box_meas ..),marked_deletion p q s g l,
    ENNReal.ofReal_mul measureReal_nonneg,markProd,mul_right_comm]
#print axioms weighted_erasure
end Corner

