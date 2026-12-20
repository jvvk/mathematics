import Potential
open Matrix Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def row (f : Pot ι) (T : Finset ι) (u : ι) :=
  1 + T.card * f (T.erase u) - ∑ v ∈ T, f (T.erase v)

omit [Fintype ι] in
lemma rowsum (f : Pot ι) (T : Finset ι) : ∑ u ∈ T, row f T u = T.card := by
  unfold row
  rw [sum_sub_distrib,sum_add_distrib, ← mul_sum,sum_const,sum_const]
  simp

omit [Fintype ι] in
lemma row_swap (f : Pot ι) {U : Finset ι} {j : ι} (hj : j ∉ U) :
    row f (insert j U) j = 1 + ∑ i ∈ U, (f U - f ((insert j U).erase i)) := by
  unfold row
  rw [sum_insert hj,erase_insert hj,card_insert_of_notMem hj,sum_sub_distrib,sum_const,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

def R (p : Rate ι) (U : Finset ι) := ∑ j ∈ Uᶜ, p U j
def op (p : Rate ι) (B : Finset ι) := LinearMap.toMatrix' (system p B)
def rhs (p : Rate ι) (B : Finset ι) : Pot ι := fun U => if U.card = B.card then -R p U else -(((Fintype.card ι - B.card : ℕ) : ℝ) * (1/2))
def solve (p : Rate ι) (B : Finset ι) := (op p B)⁻¹ *ᵥ rhs p B

lemma solve_eq {p : Rate ι} {B : Finset ι} (hp : live B.card p) :
    system p B (solve p B) = rhs p B := by
  rw [← LinearMap.toMatrix'_mulVec]
  unfold solve op
  rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (system_unit hp)),
      one_mulVec]

lemma balance {p : Rate ι} {B : Finset ι} (hp : live B.card p)
    (U : Finset ι) (hu : U.card = B.card) :
    ∑ j ∈ Uᶜ, p U j * row (solve p B) (insert j U) j = -(solve p B B) := by
  have h := congrFun (solve_eq hp) U
  simp only [system,LinearMap.coe_mk, AddHom.coe_mk,rhs,hu,ite_true] at h
  have k : (∑ j ∈ Uᶜ, p U j * row (solve p B) (insert j U) j) =
      R p U + lap p (solve p B) U := by
    unfold R lap
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [row_swap _ (mem_compl.mp hj)]
    ring
  linarith

lemma lower_C {p : Rate ι} {B : Finset ι} (hp : live B.card p)
    {l : ℝ} (hl : ∀ U : Finset ι, U.card = B.card → l ≤ R p U) :
    l ≤ -(solve p B B) := by
  obtain ⟨U,hu,hm⟩ := exists_max_image (powersetCard B.card (univ : Finset ι)) (solve p B)
    ⟨B,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have u := (mem_powersetCard.mp hu).2
  have g := (at_max hp u (fun v hv => hm v (mem_powersetCard.mpr ⟨subset_univ _,hv⟩))).1
  have h := congrFun (solve_eq hp) U
  simp [system,rhs,u] at h
  linarith [hl U u]

def blend (p : Rate ι) (t : ℝ) : Rate ι := fun U j => (1-t)/2 + t*p U j

omit [Fintype ι] [DecidableEq ι] in
lemma blend_live {p : Rate ι} {k : ℕ} (hp : live k p) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    live k (blend p t) := by
  intro U hu j hj
  unfold blend
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [← h]; norm_num
  exact add_pos_of_nonneg_of_pos (by linarith [ht.2]) (mul_pos h (hp U hu j hj))

lemma start_row (p : Rate ι) (B T : Finset ι) (u : ι) (_ht : T.card = B.card + 1) (_hu : u ∈ T) :
    row (solve (blend p 0) B) T u = 1 := by
  let f := fun _ : Finset ι => -((Fintype.card ι - B.card : ℕ) : ℝ) * (1/2)
  let p₀ := blend p 0
  have h : live B.card p₀ := by intro U _ j _; simp [p₀,blend]
  have e : solve p₀ B = f := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr (system_unit h))
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,solve_eq h]
    funext U
    by_cases he : U.card = B.card
    · simp [system,rhs,he,lap,f,R,p₀,blend,Finset.card_compl]
    · simp [system,rhs,he,f,p₀]
  change row (solve p₀ B) T u = _
  rw [e]
  simp [row,f]

lemma cont_op (p : Rate ι) (B : Finset ι) : Continuous (fun t => op (blend p t) B) := by
  apply continuous_matrix
  intro U V
  simp only [op,LinearMap.toMatrix'_apply,system,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases h : U.card = B.card
  · simp only [h,ite_true,lap,blend]
    fun_prop
  · simp only [ite_eq_right h]; exact continuous_const

lemma cont_sol {p : Rate ι} {B : Finset ι} (hp : live B.card p) (U : Finset ι) :
    ContinuousOn (fun t => solve (blend p t) B U) (Set.Icc 0 1) := by
  intro t ht
  have e := (isUnit_iff_isUnit_det _).mp (system_unit (blend_live hp ht))
  have c : ContinuousAt (fun t => (op (blend p t) B)⁻¹) t := by
    refine (continuousAt_matrix_inv _ ?_).comp (cont_op p B).continuousAt
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext x; exact Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ e.ne_zero
  apply ContinuousAt.continuousWithinAt
  have r : Continuous (fun t => rhs (blend p t) B) := by
    apply continuous_pi
    intro V
    by_cases hv : V.card = B.card
    · simp only [rhs,hv,ite_true,R,blend]
      fun_prop
    · simp only [rhs,ite_eq_right hv]; exact continuous_const
  have k : Continuous (fun x : Matrix (Finset ι) (Finset ι) ℝ × Pot ι =>
      (x.1 *ᵥ x.2) U) := (continuous_apply U).comp
        (continuous_fst.matrix_mulVec continuous_snd)
  exact k.continuousAt.comp (c.prodMk_nhds r.continuousAt)
#print axioms balance
#print axioms cont_sol
end OrderedCuts
