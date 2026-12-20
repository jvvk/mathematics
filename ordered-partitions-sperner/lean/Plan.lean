import Degrees
import Central
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1200000
variable {m k : ℕ}
def col (f : Rate (Fin m)) (U : Cuts m) := ∑ j ∈ Uᶜ, rate U j * f (insert j U) j
def Plan (m k : ℕ) : Prop := ∃ f : Rate (Fin m),
  (∀ T, T.card = k+1 → ∀ i ∈ T, 0 ≤ f T i) ∧
  (((∀ T, T.card = k+1 → ∑ i ∈ T, f T i = 1) ∧ (∀ U, U.card = k → col f U ≤ 1)) ∨
   ((∀ T, T.card = k+1 → ∑ i ∈ T, f T i ≤ 1) ∧ (∀ U, U.card = k → col f U = 1)))
lemma uniform_plan {f : Rate (Fin m)}
    (hn : ∀ T, T.card = k+1 → ∀ i ∈ T, 0 ≤ f T i)
    (hr : ∀ T, T.card = k+1 → ∑ i ∈ T, f T i = (k:ℝ)+1)
    (hc : (∀ U, U.card = k → col f U ≤ (k:ℝ)+1) ∨ (∀ U, U.card = k → (k:ℝ)+1 ≤ col f U)) :
    Plan m k := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  rcases hc with h|h
  · refine ⟨fun T i => f T i / (k+1:ℝ),fun T ht i hi => div_nonneg (hn _ ht _ hi) hp.le,
      Or.inl ⟨?_,?_⟩⟩
    · intro T ht; rw [←sum_div,hr T ht,div_self hp.ne']
    · intro U hu
      unfold col
      simp_rw [←mul_div_assoc,←sum_div]
      exact (div_le_one hp).mpr (h U hu)
  · refine ⟨fun T i => f T i / col f (T.erase i),?_,Or.inr ⟨?_,?_⟩⟩
    · intro T ht i hi
      exact div_nonneg (hn _ ht _ hi) (hp.le.trans (h _ (by have := card_erase_add_one hi; omega)))
    · intro T ht
      refine le_trans (b := ∑ i ∈ T, f T i / (k+1:ℝ)) (sum_le_sum fun i hi =>
        div_le_div_of_nonneg_left (hn _ ht _ hi) hp (h _ (by have := card_erase_add_one hi; omega))) ?_
      rw [←sum_div,hr T ht,div_self hp.ne']
    · intro U hu
      change ∑ j ∈ Uᶜ, rate U j * (f (insert j U) j / col f ((insert j U).erase j)) = 1
      conv => rhs; rw [←div_self (ne_of_gt (hp.trans_le (h U hu)))]
      unfold col at *
      rw [sum_div]
      refine sum_congr rfl fun j hj => ?_
      rw [erase_insert (mem_compl.mp hj),mul_div_assoc]
lemma central_plan (h₀ : 3 ≤ k+1) (h₁ : 104*k < 29*(m-1)) (hk : k < m) : Plan m k := by
  obtain ⟨V,_,hv⟩ := exists_subset_card_eq (s := (univ : Cuts m)) (n := k) (by simp; omega)
  subst k
  have eq (U : Cuts m) (hu : U.card = V.card) : col (row (solve rate V)) U = -(solve rate V V) :=
    balance (fun _ _ _ _ => rp _ _) U hu
  refine uniform_plan (f := row (solve rate V)) ?_ ?_ ?_
  · intro T ht i hi
    exact (central h₀ (by simpa using h₁) ht hi).le
  · intro T ht; rw [rowsum,ht,Nat.cast_add,Nat.cast_one]
  · rcases le_total (-(solve rate V V)) ((V.card:ℝ)+1) with h|h
    · exact Or.inl fun U hu => (eq U hu).le.trans h
    · exact Or.inr fun U hu => h.trans (eq U hu).ge
lemma easy_plan (h : k ≤ 1) (hk : k < m) : Plan m k := by
  refine uniform_plan (f := fun _ _ => 1) (by intros; norm_num) ?_ ?_
  · intro T ht; simp [ht]
  simp only [col,mul_one]
  by_cases b : m-k ≤ 2*(k+1)
  · left
    intro U hu
    refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)/2) fun i _ =>
      rhalf (left_pos U i) (right_pos U i)) ?_
    have hc : ((Uᶜ).card:ℝ) ≤ 2*((k:ℝ)+1) := by
      exact_mod_cast (show (Uᶜ).card ≤ 2*(k+1) by simpa [card_compl,hu] using b)
    rw [sum_const,nsmul_eq_mul]
    linarith
  · right
    intro U hu
    refine le_trans ?_ (rate_floor U)
    rw [Fintype.card_fin,hu]
    have hb : 2*(k+1)+k+1 ≤ m := by omega
    have hb : 2*((k:ℝ)+1)+k+1 ≤ m := by exact_mod_cast hb
    have hh : (k:ℝ) ≤ 1 := by exact_mod_cast h
    linarith
lemma self_left {ι : Type*} [LinearOrder ι] (U : Finset ι) (i : ι) :
    leftN (insert i U) i = leftN U i := by
  have e : beforeSet (insert i U) i = beforeSet U i := by
    ext j; rw [before_mem,before_mem]
    refine ⟨fun ⟨x,y,z⟩ => ⟨(mem_insert.mp x).resolve_left y.ne,y,fun t a b =>
      (mem_insert.mp (z t a b)).resolve_left b.ne⟩,
      fun ⟨x,y,z⟩ => ⟨mem_insert_of_mem x,y,fun t a b => mem_insert_of_mem (z t a b)⟩⟩
  rw [leftN,e]; rfl
lemma outer_plan (h : 29*(m-1) ≤ 104*k) : Plan m k := by
  let f (T : Cuts m) (i : Fin m) := D (leftN T i) (rightN T i) / outD T
  have hn (T : Cuts m) (ht : T.card = k+1) (i : Fin m) (_ : i ∈ T) : 0 ≤ f T i :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Hnn _) (Hnn _))) (out_pos T (by omega)).le
  refine ⟨f,hn,Or.inl ⟨?_,?_⟩⟩
  · intro T ht
    unfold f
    rw [←sum_div]
    exact div_self (out_pos T (by omega)).ne'
  · intro U hu
    let g (j : Fin m) := H (leftN U j) + H (rightN U j)
    refine le_trans (b := ∑ j ∈ Uᶜ, g j / inD U) ?_ ?_
    · refine sum_le_sum fun j hj => ?_
      have e := mem_compl.mp hj
      have he : rightN (insert j U) j = rightN U j := by
        rw [←dual_left,←dual_left U j]
        exact self_left (ι:=(Fin m)ᵒᵈ) U j
      have t := compare_deg U (by rw [hu]; exact h) j e
      have p : 0 < ((leftN U j + rightN U j).choose (leftN U j) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
      unfold rate r f D
      rw [self_left,he,←mul_div_assoc,←mul_assoc,one_div_mul_cancel p.ne',one_mul]
      have pos : g j ≤ inD U := single_le_sum (f := g) (fun i _ => add_nonneg (Hnn _) (Hnn _)) hj
      change g j / _ ≤ _
      rcases (add_nonneg (Hnn (leftN U j)) (Hnn (rightN U j))).eq_or_lt with hz|hz
      · have : g j = 0 := hz.symm
        simp [this]
      · exact div_le_div_of_nonneg_left hz.le (hz.trans_le pos) t
    · rw [←sum_div]
      change inD U / inD U ≤ 1
      by_cases a : inD U = 0
      · simp [a]
      · rw [div_self a]
theorem all_plans (hk : k < m) : Plan m k := by
  by_cases h : k ≤ 1
  · exact easy_plan h hk
  rcases lt_or_ge (104*k) (29*(m-1)) with e|e
  · exact central_plan (by omega) e hk
  · exact outer_plan e
#print axioms all_plans
end OrderedCuts

