import Shake
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Corner.Bands
lemma coords_le (s : Set Line) : coords s ≤ (inferInstanceAs (MeasurableSpace Pattern)) := by
  refine iSup_le fun i => iSup_le fun _ => (measurable_pi_apply i).comap_le
lemma independent_cells (p q : Bias) {s t : Set Line} (d : Disjoint s t) :
    Indep (coords s) (coords t) (law p q) := by
  let M (i : Line) : MeasurableSpace Pattern := MeasurableSpace.comap (fun w => w i) inferInstance
  have l (i : Line) : M i ≤ (inferInstanceAs (MeasurableSpace Pattern)) :=
    (measurable_pi_apply i).comap_le
  have k : iIndep M (law p q) :=
    iIndepFun_infinitePi (P:=coin p q) (X:=fun _ x => x) (fun _ => measurable_id)
  exact indep_iSup_of_disjoint l k d
structure Cost (p q : Bias) (s : Set Line) (F : Pattern → ℝ≥0∞) (c : ℝ) : Prop where
  pos : 0 ≤ c
  meas : Measurable F
  localFn : ∀ w v, EqOn w v s → F w=F v
  bound : (∫⁻ w, F w ∂law p q) ≤ ENNReal.ofReal c
variable {p q : Bias} {s t : Set Line} {F G : Pattern → ℝ≥0∞} {a b : ℝ}
lemma Cost.restricted (u : Cost p q s F a) : Measurable[coords s, inferInstance] F := by
  intro D h
  exact restricted_meas (u.meas h) (fun w v k => by simp only [mem_preimage,u.localFn w v k])
lemma Cost.extend (u : Cost p q s F a) (h : s ⊆ t) (k : a ≤ b) : Cost p q t F b :=
  ⟨u.pos.trans k,u.meas,fun w v e => u.localFn w v (e.mono h),u.bound.trans (ENNReal.ofReal_le_ofReal k)⟩
lemma Cost.mul (u : Cost p q s F a) (v : Cost p q t G b) (d : Disjoint s t) :
    Cost p q (s ∪ t) (fun w => F w * G w) (a*b) := by
  refine ⟨mul_nonneg u.pos v.pos,u.meas.mul v.meas,fun w y e => ?_,?_⟩
  · rw [u.localFn w y (e.mono subset_union_left),v.localFn w y (e.mono subset_union_right)]
  · rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (coords_le s) (coords_le t) (independent_cells p q d) u.restricted v.restricted,
      ENNReal.ofReal_mul u.pos]
    exact mul_le_mul' u.bound v.bound
lemma Cost.plus (u : Cost p q s F a) (v : Cost p q t G b) :
    Cost p q (s ∪ t) (fun w => F w + G w) (a+b) := by
  refine ⟨add_nonneg u.pos v.pos,u.meas.add v.meas,fun w y e => ?_,?_⟩
  · rw [u.localFn w y (e.mono subset_union_left),v.localFn w y (e.mono subset_union_right)]
  · rw [lintegral_add_left u.meas,ENNReal.ofReal_add u.pos v.pos]
    exact add_le_add u.bound v.bound
lemma constant (p q : Bias) {a : ℝ} (ha : 0 ≤ a) : Cost p q ∅ (fun _ => ENNReal.ofReal a) a :=
  ⟨ha,measurable_const,fun _ _ _ => rfl,by simp⟩
lemma Cost.product {ι : Type} {D : ι → Set Line} {G : ι → Pattern → ℝ≥0∞} (r : Finset ι)
    (h : ∀ i ∈ r, Cost p q (D i) (G i) a)
    (d : ∀ i ∈ r, ∀ j ∈ r, i ≠ j → Disjoint (D i) (D j)) :
    Cost p q (⋃ i ∈ r, D i) (fun w => ∏ i ∈ r, G i w) (a^r.card) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa using constant p q (zero_le_one' ℝ)
  | @insert i r hi ih =>
    have k := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj l hl => d j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl))
    have t : Disjoint (D i) (⋃ j ∈ r, D j) := by
      apply Set.disjoint_left.mpr
      intro z u v
      obtain ⟨j,hj,f⟩ := mem_iUnion₂.mp v
      exact Set.disjoint_left.mp (d i (by simp) j (by simp [hj]) (by rintro rfl; contradiction)) u f
    simpa [Finset.prod_insert hi,hi,pow_succ',Finset.mem_insert] using (h i (by simp)).mul k t
#print axioms Cost.product
end Corner.Bands

