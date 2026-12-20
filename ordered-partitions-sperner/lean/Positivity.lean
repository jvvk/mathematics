import LocalBounds
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1400000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Rate ι} {L s c₀ q t : ℝ} {B : Finset ι}
variable (H : Bounds r B.card L s c₀ q)
include H
lemma blended (ht : t ∈ Set.Icc (0:ℝ) 1) : live B.card (blend r t) :=
  blend_live (fun U _ j hj => H.pos U j hj) ht

lemma capacity (ht : t ∈ Set.Icc (0:ℝ) 1) :
    c₀ ≤ -solve (blend r t) B B / ((B.card:ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply lower_C (blended H ht)
  intro U hu
  exact (H.floorR _ hu).trans (sum_le_sum fun j hj => (blend_bounds H ht U j (mem_compl.mp hj)).1)

lemma positive_at (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : Good B.card (solve (blend r t) B))
    {T : Finset ι} (hc : T.card = B.card+1) {u : ι} (hu : u ∈ T) :
    0 < row (solve (blend r t) B) T u := by
  let p := blend r t
  let f := solve p B
  let h := (B.card:ℝ)+1
  have hp : 0 < h := by unfold h; positivity
  let E := univ.filter (fun e : Finset ι × ι => e.1.card = B.card+1 ∧ e.2 ∈ e.1)
  let X := fun e : Finset ι × ι => W r L s e.1 e.2 * row f e.1 e.2
  obtain ⟨⟨A,v⟩,hA,hmax⟩ := exists_max_image E X
    ⟨(T,u),mem_filter.mpr ⟨mem_univ _,hc,hu⟩⟩
  obtain ⟨ha,hv⟩ := (mem_filter.mp hA).2
  change A.card = B.card + 1 at ha
  change v ∈ A at hv
  let M := W r L s A v * row f A v
  have mp : 0 ≤ M := mul_nonneg (wpos H A v).le (hx A ha v hv)
  have hm : Maxed r B.card L s f M :=
    fun P hP i hi => hmax (P,i) (mem_filter.mpr ⟨mem_univ _,hP,hi⟩)
  by_contra! bad
  have hz : row f T u = 0 := le_antisymm bad (hx T hc u hu)
  apply no_zero (m:=t*M) H.cp (capacity H ht) (by positivity) H.qn H.test
  · have eq := local_equation (blended H ht) ha hv
    have k := outward H ht hx hm ha hv rfl
    dsimp only at eq k
    rw [eq] at k
    have ll := (lost_bounds H ht hx hm ha mp).2
    have e := (sides H ht hx hm ha hv mp).1
    have ah : (A.card:ℝ) = h := by unfold h; exact_mod_cast ha
    rw [ah] at k ll
    change t*M ≤ -f B / h + 1/2 + q*(t*M)
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_add,mul_div_cancel₀ _ hp.ne']
    unfold incoming at k
    unfold f p at *
    linarith only [k,ll,mul_nonneg (show 0 ≤ h+1 by positivity) e]
  · have eq := local_equation (blended H ht) hc hu
    have ch : (T.card:ℝ) = h := by unfold h; exact_mod_cast hc
    change row (solve (blend r t) B) T u = 0 at hz
    dsimp only at eq
    rw [hz,mul_zero,ch] at eq
    have ll := (lost_bounds H ht hx hm hc mp).1
    have e := (sides H ht hx hm hc hu mp).2
    have k := in_pos H ht hx hc hu
    unfold incoming at k
    change -f B / h ≤ (1+1/h)*(q*(t*M))
    rw [div_le_iff₀ hp,show (1+1/h)*(q*(t*M))*h = (h+1)*(t*q*M) by field_simp]
    unfold f p at *
    linarith only [eq,ll,k,mul_le_mul_of_nonneg_left e (show 0 ≤ h+1 by positivity)]

lemma row_cont (T : Finset ι) (u : ι) :
    ContinuousOn (fun t => row (solve (blend r t) B) T u) (Set.Icc 0 1) := by
  have c : ∀ U, ContinuousOn (fun t => solve (blend r t) B U) (Set.Icc 0 1) :=
    cont_sol (fun V _ j hj => H.pos V j hj)
  unfold row
  fun_prop

theorem strictly_positive {T : Finset ι} (hc : T.card = B.card+1) {u : ι} (hu : u ∈ T) :
    0 < row (solve r B) T u := by
  let E := univ.filter (fun e : Finset ι × ι => e.1.card = B.card+1 ∧ e.2 ∈ e.1)
  let g := fun t (e : Finset ι × ι) => row (solve (blend r t) B) e.1 e.2
  have he : (T,u) ∈ E := mem_filter.mpr ⟨mem_univ _,hc,hu⟩
  have ne : E.Nonempty := ⟨_,he⟩
  let m := fun t => E.inf' ne (g t)
  have c : ContinuousOn m (Set.Icc (0:ℝ) 1) :=
    ContinuousOn.finset_inf'_apply (f:=fun e t => g t e) ne (fun e _ => row_cont H e.1 e.2)
  have p : 0 < m 0 := by
    apply (lt_inf'_iff _).mpr
    intro e h
    obtain ⟨a,b⟩ := (mem_filter.mp h).2
    unfold g
    rw [start_row r B e.1 e.2 a b]
    norm_num
  by_contra! bad
  have last : m 1 ≤ 0 := by
    apply le_trans (inf'_le _ he)
    unfold g
    rw [show blend r 1 = r by ext; simp [blend]]
    exact bad
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc' zero_le_one c
    (show (0:ℝ) ∈ Set.Icc (m 1) (m 0) from ⟨last,p.le⟩)
  have good : Good B.card (solve (blend r t) B) := by
    intro A a i b
    rw [← h]
    exact inf'_le (g t) (show (A,i) ∈ E from mem_filter.mpr ⟨mem_univ _,a,b⟩)
  have pos : 0 < m t := by
    apply (lt_inf'_iff _).mpr
    intro e V
    obtain ⟨a,b⟩ := (mem_filter.mp V).2
    exact positive_at H ht good a b
  exact pos.ne h.symm
#print axioms strictly_positive
end OrderedCuts
