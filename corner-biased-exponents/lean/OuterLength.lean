import TotalMean
open Set MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner
def outerLen (d : ℤ) (a : Bounds) (h : ℕ) (w : Pattern) :=
  ∑' c : Bounds, ∑' s : Finset Site, countMark (boxEvent d h a c s) s.card w
lemma outer_meas (d : ℤ) (a : Bounds) (h : ℕ) : Measurable (outerLen d a h) :=
  Measurable.tsum fun _ => Measurable.tsum fun _ => measurable_const.indicator (box_meas ..)
variable {w : Pattern} {d : ℤ} {a c : Bounds} {h : ℕ}
lemma Pair.fixed (p : Pair w d a c h) : w ∈ fixedPair d h a c :=
  ⟨p.2.2.2 true,p.2.2.2 false⟩
lemma Pair.finish (p : Pair w d a c h) {r : Bounds} (v : w ∈ fixedPair d h a r) : c = r := by
  funext b
  exact (p.2.2.2 b).finish (((fixed_iff w b d h a r).mp v).1)
lemma Pair.outer {s : Finset Site} (p : Pair w d a c h) (u : Spans w a c s) :
    outerLen d a h w = ↑s.card := by
  unfold outerLen
  rw [tsum_eq_single c,tsum_eq_single s,countMark,indicator_of_mem (show w ∈ boxEvent d h a c s from ⟨p,u⟩)]
  · intro t ht
    exact indicator_of_notMem (fun e : w ∈ boxEvent d h a c t => ht (p.spanning.unique e.2 u)) _
  · intro r hr
    exact ENNReal.tsum_eq_zero.mpr fun t => indicator_of_notMem
      (fun e : w ∈ boxEvent d h a r t => hr (p.finish e.1.fixed).symm) _
lemma outer_zero (k : ¬ ∃ c, Pair w d a c h) : outerLen d a h w = 0 :=
  ENNReal.tsum_eq_zero.mpr fun c => ENNReal.tsum_eq_zero.mpr fun s => indicator_of_notMem
    (fun e : w ∈ boxEvent d h a c s => k ⟨c,e.1⟩) _
lemma Pair.before (p : Pair w d a c h) : preCount d a h w = ↑(total w d a c h) := by
  unfold preCount
  rw [tsum_eq_single c,counted,indicator_of_mem p.fixed]
  intro r hr
  exact indicator_of_notMem (fun e => hr (p.finish e).symm) _
theorem outer_le (d : ℤ) (a : Bounds) (h : ℕ) (w : Pattern) :
    outerLen d a h w ≤ preCount d a h w := by
  by_cases g : ∃ c, Pair w d a c h
  · obtain ⟨c,p⟩ := g
    obtain ⟨s,u⟩ := p.exists_spanning
    rw [p.outer u,p.before,p.accounting u,Nat.cast_add]
    exact le_self_add
  · rw [outer_zero g]; exact bot_le
def outerWeight (p q : Bias) (d : ℤ) (a : Bounds) (h : ℕ) :=
  (∫⁻ w, outerLen d a h w ∂law p q).toReal
theorem outer_mean (p q : Bias) (hd : d=1 ∨ d= -1) (a : Bounds) (h : ℕ) :
    Mean p q (outerLen d a h) (outerWeight p q d a h) := by
  refine ⟨outer_meas ..,(ENNReal.ofReal_toReal ?_).symm⟩
  apply ne_of_lt
  apply lt_of_le_of_lt (lintegral_mono (outer_le d a h))
  rw [(preCount_mean p q hd a h).2]
  exact ENNReal.ofReal_lt_top
#print axioms outer_mean
end Corner

