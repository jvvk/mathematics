import LeanProofs.NgonHalfDisc.Envelope
import LeanProofs.NgonHalfDisc.Identity
/-! A simplex cut by the sign of the affine interpolant of its vertex values.
The distinguished vertex has value a. The free vertices have values w. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise
namespace Ngon.Envelope
variable {k : ℕ}
def pos (a : ℝ) (w : Vec k) := {x : Vec k | 0 < a*slack x + ∑ i, w i*x i}
def cell (a : ℝ) (w : Vec k) := pos a w ∩ simplex k
def V (a : ℝ) (w : Vec k) := (law k).real (pos a w)

lemma measurable_pos (a : ℝ) (w : Vec k) : MeasurableSet (pos a w) :=
  measurableSet_lt measurable_const (by unfold slack; fun_prop)
lemma measurable_cell (a : ℝ) (w : Vec k) : MeasurableSet (cell a w) :=
  (measurable_pos a w).inter measurable_simplex

lemma cell_join (a b : ℝ) (w : Vec k) (x : Vec k) (t : ℝ) :
    join t x ∈ cell a (join b w) ↔
    (∀ i, 0 ≤ x i) ∧ t ∈ Ico 0 (slack x) ∧
    0 < a*(slack x-t) + b*t + ∑ i, w i*x i := by
  simp only [cell,pos,mem_inter_iff,mem_ofPred_eq,slack,simplex,Fin.sum_univ_succ,
    Fin.forall_fin_succ,join,Fin.cons_zero,Fin.cons_succ,mem_Ico]
  rw [show turn-(t+∑ i,x i) = turn-(∑ i,x i)-t by ring,← add_assoc (a*_),
    lt_sub_iff_add_lt]
  tauto

def lengthAt (a b : ℝ) (w x : Vec k) :=
  volume {t | join t x ∈ cell a (join b w)}
lemma volume_cell (a b : ℝ) (w : Vec k) :
    volume (cell a (join b w)) = ∫⁻ x, lengthAt a b w x := by
  rw [← join_law.measure_preimage (measurable_cell a (join b w)).nullMeasurableSet,
    Measure.prod_apply_symm ((measurable_cell _ _).preimage join_law.measurable)]
  rfl

lemma length_split (a b : ℝ) (w x : Vec k) {r : ℝ} (hr : 0 < r) (hu : r < 1)
    (d : ℝ) (hd : d = (1-r)*a+r*b) :
    lengthAt a b w x = ENNReal.ofReal r * lengthAt a d w x +
      ENNReal.ofReal (1-r) * lengthAt d b w x := by
  let f := fun a b => {t : ℝ | join t x ∈ cell a (join b w)}
  let u := r*slack x
  have h₁ : f a b ∩ Iio u = r • f a d := by
    ext t
    obtain ⟨s,rfl⟩ : ∃ s : ℝ, r • s = t := ⟨r⁻¹ • t,smul_inv_smul₀ hr.ne' _⟩
    rw [smul_mem_smul_set_iff₀ hr.ne']
    simp only [f,u,mem_inter_iff,mem_ofPred_eq,cell_join,mem_Iio,mem_Ico,
      smul_eq_mul,mul_nonneg_iff_of_pos_left hr,mul_lt_mul_iff_right₀ hr]
    rw [show a*(slack x-r*s)+b*(r*s) = a*(slack x-s)+d*s by rw [hd]; ring]
    constructor
    · exact fun h => ⟨h.1.1,⟨h.1.2.1.1,h.2⟩,h.1.2.2⟩
    · rintro ⟨h,⟨h',h''⟩,he⟩
      exact ⟨⟨h,⟨h',(mul_le_of_le_one_left h' hu.le).trans_lt h''⟩,he⟩,h''⟩
  have hp := sub_pos.mpr hu
  have h₂ : (fun t => t+u) ⁻¹' (f a b ∩ Ici u) = (1-r) • f d b := by
    ext t
    obtain ⟨s,rfl⟩ : ∃ s : ℝ, (1-r) • s = t :=
      ⟨(1-r)⁻¹ • t,smul_inv_smul₀ hp.ne' _⟩
    rw [smul_mem_smul_set_iff₀ hp.ne']
    simp only [f,u,mem_preimage,mem_inter_iff,mem_ofPred_eq,cell_join,mem_Ici,mem_Ico,
      smul_eq_mul,le_add_iff_nonneg_left,mul_nonneg_iff_of_pos_left hp]
    rw [show a*(slack x-((1-r)*s+r*slack x))+b*((1-r)*s+r*slack x) =
      d*(slack x-s)+b*s by rw [hd]; ring]
    have e : (1-r)*s+r*slack x < slack x ↔ s < slack x := by
      rw [← mul_lt_mul_iff_right₀ hp (b := s) (c := slack x)]
      constructor <;> intro <;> linarith
    rw [e]
    constructor
    · exact fun h => ⟨h.1.1,⟨h.2,h.1.2.1.2⟩,h.1.2.2⟩
    · rintro ⟨h,⟨h',h''⟩,he⟩
      exact ⟨⟨h,⟨add_nonneg (mul_nonneg hp.le h') (mul_nonneg hr.le (h'.trans h''.le)),h''⟩,he⟩,h'⟩
  change volume (f a b) = _ * volume (f a d) + _ * volume (f d b)
  rw [← measure_inter_add_sdiff (f a b) (measurableSet_Iio (a := u)) (μ := volume),
    sdiff_eq,compl_Iio,h₁,← measure_preimage_add_right volume u (f a b ∩ Ici u),h₂,
    volume.addHaar_smul,volume.addHaar_smul]
  simp [abs_of_pos hr,abs_of_pos hp]

theorem split_V (a b : ℝ) (w : Vec k) {r : ℝ} (hr : 0 < r) (hu : r < 1)
    (d : ℝ) (hd : d = (1-r)*a+r*b) :
    V a (join b w) = r * V a (join d w) + (1-r) * V d (join b w) := by
  have hm (a b : ℝ) : Measurable (lengthAt a b w) :=
    measurable_measure_prodMk_right ((measurable_cell a (join b w)).preimage join_law.measurable)
  have h : law (k+1) (pos a (join b w)) =
      ENNReal.ofReal r * law (k+1) (pos a (join d w)) +
      ENNReal.ofReal (1-r) * law (k+1) (pos d (join b w)) := by
    simp only [law_apply,← cell.eq_def,volume_cell]
    simp_rw [length_split a b w _ hr hu d hd]
    rw [lintegral_add_left ((hm a d).const_mul _),lintegral_const_mul _ (hm a d),
      lintegral_const_mul _ (hm d b)]
    ring
  simp only [V,measureReal_def]
  rw [h,ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal (sub_pos.mpr hu).le]

lemma slice_pos (a : ℝ) (w : Vec k) (y : Vec k) {u : ℝ} (hu : 0 < u) :
    slice u y ∈ pos a (join 0 w) ↔ y ∈ pos a w := by
  have ht := turn_pos
  have he : slack (slice u y) = (u/turn)*slack y := by
    rw [slice_slack]; simp [X,full,join]; ring
  simp only [pos,mem_ofPred_eq,he,Fin.sum_univ_succ (fun i => join 0 w i * slice u y i)]
  have h (i : Fin k) : join 0 w i.succ * slice u y i.succ = (u/turn)*(w i*y i) := by
    simp [slice,join]; ring
  simp_rw [h]
  rw [show join 0 w 0 = 0 from rfl,zero_mul,zero_add,← Finset.mul_sum,
    mul_left_comm a,← mul_add,mul_pos_iff_of_pos_left (div_pos hu ht)]

lemma cell_fiber (a : ℝ) (w : Vec k) (u : ℝ) :
    volume {x | join (turn-u) x ∈ cell a (join 0 w)} =
      law k (pos a w) * volume {x : Vec k | join (turn-u) x ∈ simplex (k+1)} := by
  by_cases hu : 0 < u
  · have hp := div_pos hu turn_pos
    by_cases hv : u ≤ turn
    · have he : {x | join (turn-u) x ∈ cell a (join 0 w)} = (u/turn) • cell a w := by
        ext x
        obtain ⟨y,rfl⟩ : ∃ y : Vec k, (u/turn) • y = x :=
          ⟨(u/turn)⁻¹ • x,smul_inv_smul₀ hp.ne' _⟩
        change slice u y ∈ cell a (join 0 w) ↔ _
        rw [smul_mem_smul_set_iff₀ hp.ne',cell,mem_inter_iff,slice_pos a w y hu,
          slice_simplex hu,and_iff_right hv]
        rfl
      have hs : {x : Vec k | join (turn-u) x ∈ simplex (k+1)} = (u/turn) • simplex k := by
        ext x
        obtain ⟨y,rfl⟩ : ∃ y : Vec k, (u/turn) • y = x :=
          ⟨(u/turn)⁻¹ • x,smul_inv_smul₀ hp.ne' _⟩
        change slice u y ∈ simplex (k+1) ↔ _
        rw [smul_mem_smul_set_iff₀ hp.ne',slice_simplex hu,and_iff_right hv]
      have hn : density k * volume (simplex k) = 1 := by
        simpa only [law_apply,univ_inter] using (measure_univ (μ := law k))
      rw [he,hs,volume.addHaar_smul,volume.addHaar_smul,law_apply,cell]
      generalize ENNReal.ofReal _ = v
      calc
        _ = v * volume (pos a w ∩ simplex k) * (density k * volume (simplex k)) := by rw [hn,mul_one]
        _ = _ := by ring
    · have h (x : Vec k) : join (turn-u) x ∉ simplex (k+1) :=
        fun hx => hv (sub_nonneg.mp (hx.1 0))
      simp [cell,h]
  · have h (x : Vec k) : join (turn-u) x ∉ simplex (k+1) := by
      intro hx
      simp only [simplex,mem_ofPred_eq,join,Fin.sum_univ_succ,Fin.forall_fin_succ,
        Fin.cons_zero,Fin.cons_succ] at hx
      linarith [hx.2, Finset.sum_nonneg (s := Finset.univ) (fun i _ => hx.1.2 i)]
    simp [cell,h]

theorem drop_zero (a : ℝ) (w : Vec k) : V a (join 0 w) = V a w := by
  have hp := join_law (m := k) |>.comp
    (((volume : Measure ℝ).measurePreserving_sub_left turn).prod
      (MeasurePreserving.id (volume : Measure (Vec k))))
  have hv (s : Set (Vec (k+1))) (hs : MeasurableSet s) :
      volume s = ∫⁻ u, volume {x : Vec k | join (turn-u) x ∈ s} := by
    rw [← hp.measure_preimage hs.nullMeasurableSet,Measure.prod_apply (hs.preimage hp.measurable)]
    rfl
  have h : volume (cell a (join 0 w)) = law k (pos a w) * volume (simplex (k+1)) := by
    rw [hv _ (measurable_cell _ _),hv _ measurable_simplex]
    simp_rw [cell_fiber]
    rw [lintegral_const_mul' _ _ (measure_ne_top _ _)]
  have hn : density (k+1) * volume (simplex (k+1)) = 1 := by
    simpa only [law_apply,univ_inter] using (measure_univ (μ := law (k+1)))
  rw [V,V,measureReal_def,measureReal_def,law_apply,← cell.eq_def,h,mul_left_comm,hn,mul_one]

lemma swap_V (a b : ℝ) (w : Vec k) : V a (join b w) = V b (join a w) := by
  rw [V,V,← (exchange_law 0).measureReal_preimage
    (measurable_pos a (join b w)).nullMeasurableSet]
  apply congrArg (fun s => (law (k+1)).real s)
  ext x
  simp only [mem_preimage,pos,mem_ofPred_eq,slack_exchange]
  simp [Fin.sum_univ_succ,join,exchange,add_left_comm]

theorem fraction_recurrence {a b : ℝ} (ha : a ≤ 0) (hb : 0 < b) (w : Vec k) :
    V a (join b w) = (b*V b w-a*V a w)/(b-a) := by
  have hp : 0 < b-a := by linarith
  rcases ha.eq_or_lt with h|h
  · rw [h,swap_V,drop_zero]; field_simp; ring
  have hr : 0 < -a/(b-a) := div_pos (by linarith) hp
  have hu : -a/(b-a) < 1 := (div_lt_one hp).mpr (by linarith)
  rw [split_V a b w hr hu 0 (by field_simp; ring),drop_zero,swap_V 0 b,drop_zero]
  field_simp; ring

theorem fraction_zero {a : ℝ} (w : Vec k) (ha : a ≤ 0) (hw : ∀ i, w i ≤ 0) :
    V a w = 0 := by
  have h : ∀ᵐ x ∂law k, x ∉ pos a w := by
    filter_upwards [ae_simplex] with x hx
    exact not_lt.mpr (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha
      (sub_nonneg.mpr hx.2.le)) (Finset.sum_nonpos (s := Finset.univ) fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (hw i) (hx.1 i)))
  rw [V,measureReal_def,show law k (pos a w) = 0 by simpa [ae_iff] using h,ENNReal.toReal_zero]

theorem fraction_one {a : ℝ} (w : Vec k) (ha : 0 < a) (hw : ∀ i, 0 ≤ w i) :
    V a w = 1 := by
  have h : pos a w =ᵐ[law k] univ := by
    filter_upwards [ae_simplex] with x hx
    exact iff_true_intro (add_pos_of_pos_of_nonneg (mul_pos ha (sub_pos.mpr hx.2))
      (Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (hx.1 i)))
  rw [V,measureReal_congr h,probReal_univ]
end Ngon.Envelope
