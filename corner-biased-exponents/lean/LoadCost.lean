import BlockCosts
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Corner.Bands
lemma load_cost (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0) {t : ℕ} {s : ℝ}
    (h : |4*s| ≤ 1) (g : s^2*t ≤ 1) :
    Cost p q (strip b x (x+2*t)) (load b x t s) ceilingCost := by
  refine ⟨ceiling_pos.le,Measurable.tsum (fun m => measurable_const.indicator (shake_meas ..)),
    ?_,load_bound p q b e h g⟩
  intro w v k
  apply tsum_congr
  intro m
  have l : w ∈ shaking b x t s m ↔ v ∈ shaking b x t s m :=
    or_congr (hit_dep b x t _ _ w v k) (hit_dep b x t _ _ w v k)
  by_cases u : v ∈ shaking b x t s m
  · rw [indicator_of_mem u,indicator_of_mem (l.mpr u)]
  · rw [indicator_of_notMem u,indicator_of_notMem (mt l.mp u)]
lemma load_ge (w : Pattern) (b : Bool) (x : ℤ) (t : ℕ) (s : ℝ) {j : ℕ} (u : j ≤ t) :
    ENNReal.ofReal (Real.exp |s*((altitude w b (x+2*j):ℝ) - altitude w b x)|) ≤ load b x t s w := by
  let y := s*((altitude w b (x+2*j):ℝ) - altitude w b x)
  let m := ⌊|y|⌋₊
  have e : w ∈ shaking b x t s m := by
    have h : (m:ℝ) ≤ |y| := Nat.floor_le (abs_nonneg _)
    rcases le_abs.mp h with h|h
    · exact Or.inl ⟨j,u,by unfold y at h; linarith⟩
    · exact Or.inr ⟨j,u,by unfold y at h; linarith⟩
  unfold load
  refine le_trans ?_ (ENNReal.le_tsum m)
  rw [indicator_of_mem e]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (Nat.lt_floor_add_one |y|).le)
def drift (w : Pattern) (b : Bool) (i : ℤ) := (altitude w b (2*i):ℝ)
def segment (b : Bool) (l r : ℤ) := strip b (2*l) (2*r)
def toll (b : Bool) (l r : ℤ) (s : ℝ) := load b (2*l) (r-l).toNat s
lemma toll_cost (p q : Bias) (b : Bool) {l r : ℤ} {s : ℝ}
    (le : l ≤ r) (h : |4*s| ≤ 1) (g : s^2*((r:ℝ)-l) ≤ 1) :
    Cost p q (segment b l r) (toll b l r s) ceilingCost := by
  have E : (↑(r-l).toNat:ℝ) = r-(l:ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  have k := load_cost p q b (x:=2*l) (t:=(r-l).toNat) (by omega) h (by rwa [E])
  rw [show 2*l+2*↑(r-l).toNat=2*r by omega] at k
  exact k
lemma toll_ge (w : Pattern) (b : Bool) {l r i : ℤ} (s : ℝ) (u : l ≤ i) (v : i ≤ r) :
    ENNReal.ofReal (Real.exp |s*(drift w b i - drift w b l)|) ≤ toll b l r s w := by
  have k := load_ge w b (2*l) (r-l).toNat s (j:=(i-l).toNat) (by omega)
  rw [show 2*l+2*↑(i-l).toNat=2*i by omega] at k
  exact k
#print axioms toll_ge
end Corner.Bands

