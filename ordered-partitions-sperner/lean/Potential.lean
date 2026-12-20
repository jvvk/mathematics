import Mathlib
open Finset Matrix
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 900000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Rate (ι : Type*) := Finset ι → ι → ℝ
abbrev Pot (ι : Type*) := Finset ι → ℝ
def live (k : ℕ) (p : Rate ι) := ∀ U : Finset ι, U.card = k → ∀ j, j ∉ U → 0 < p U j

def lap (p : Rate ι) (f : Pot ι) (U : Finset ι) :=
  ∑ j ∈ Uᶜ, p U j * ∑ i ∈ U, (f U - f ((insert j U).erase i))

omit [Fintype ι] in
lemma swap_card {U : Finset ι} {i j : ι} (hi : i ∈ U) (hj : j ∉ U) :
    ((insert j U).erase i).card = U.card := by
  rw [card_erase_of_mem (mem_insert_of_mem hi),card_insert_of_notMem hj,Nat.add_sub_cancel]

lemma at_max {p : Rate ι} {f : Pot ι} {k : ℕ} (hp : live k p)
    {U : Finset ι} (hu : U.card = k) (hm : ∀ V : Finset ι, V.card = k → f V ≤ f U) :
    0 ≤ lap p f U ∧ (lap p f U = 0 → ∀ j ∉ U, ∀ i ∈ U, f ((insert j U).erase i) = f U) := by
  have h (j : ι) (hj : j ∈ Uᶜ) (i : ι) (hi : i ∈ U) :
      0 ≤ f U - f ((insert j U).erase i) :=
    sub_nonneg.mpr (hm _ ((swap_card hi (mem_compl.mp hj)).trans hu))
  have a (j : ι) (hj : j ∈ Uᶜ) :
      0 ≤ p U j * ∑ i ∈ U, (f U - f ((insert j U).erase i)) :=
    mul_nonneg (hp U hu j (mem_compl.mp hj)).le (sum_nonneg (h j hj))
  refine ⟨sum_nonneg a,?_⟩
  intro he j hj i hi
  have z := (sum_eq_zero_iff_of_nonneg a).mp he j (mem_compl.mpr hj)
  have g := (mul_eq_zero.mp z).resolve_left (hp U hu j hj).ne'
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (h j (mem_compl.mpr hj))).mp g i hi)).symm

lemma propagate {p : Rate ι} {f : Pot ι} {k : ℕ} (hp : live k p)
    (he : ∀ U : Finset ι, U.card = k → lap p f U = 0)
    (V : Finset ι) (hv : V.card = k) (U : Finset ι) (hu : U.card = k)
    (hm : ∀ W : Finset ι, W.card = k → f W ≤ f U) : f V = f U := by
  induction hn : (V \ U).card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases h : V ⊆ U
    · exact congrArg f (eq_of_subset_of_card_le h (by omega))
    obtain ⟨j,hj,hju⟩ := not_subset.mp h
    have h' : ¬ U ⊆ V := fun sub => h (eq_of_subset_of_card_le sub (by omega) ▸ Subset.rfl)
    obtain ⟨i,hi,hiv⟩ := not_subset.mp h'
    let W := (insert j U).erase i
    have hw : W.card = k := (swap_card hi hju).trans hu
    have g : f W = f U := (at_max hp hu hm).2 (he U hu) j hju i hi
    have lt : (V \ W).card < n := by
      rw [← hn]
      apply card_lt_card
      refine ⟨?_,?_⟩
      · intro x hx
        have h1 := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨h1.1, fun hx' => h1.2 (mem_erase.mpr
          ⟨fun e => hiv (e ▸ h1.1),mem_insert_of_mem hx'⟩)⟩
      · intro sub
        have q := sub (mem_sdiff.mpr ⟨hj,hju⟩)
        exact (mem_sdiff.mp q).2 (mem_erase.mpr ⟨fun e => hiv (e ▸ hj),mem_insert_self ..⟩)
    exact (ih _ lt W hw (by rw [g]; exact hm) rfl).trans g

def system (p : Rate ι) (B : Finset ι) : Pot ι →ₗ[ℝ] Pot ι where
  toFun f U := if U.card = B.card then lap p f U + f B else f U
  map_add' f g := by
    ext U
    simp only [Pi.add_apply]
    split_ifs
    · unfold lap
      simp_rw [Pi.add_apply,add_sub_add_comm, sum_add_distrib, mul_add, sum_add_distrib]
      ring
    · rfl
  map_smul' r f := by
    ext U
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs
    · unfold lap
      simp only [Pi.smul_apply,smul_eq_mul, ← mul_sub]
      rw [mul_add,mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, mul_left_comm]
    · rfl

lemma system_unit {p : Rate ι} {B : Finset ι} (hp : live B.card p) :
    IsUnit (LinearMap.toMatrix' (system p B)) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g h
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at h
  let d := f-g
  have hd : system p B d = 0 := by unfold d; rw [map_sub,h,sub_self]
  have lapd (U : Finset ι) (hu : U.card = B.card) : lap p d U = -d B := by
    have h' := congrFun hd U
    simp [system,hu] at h'
    linarith
  let S := powersetCard B.card (univ : Finset ι)
  have hs : S.Nonempty := ⟨B,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  obtain ⟨U,hu,m⟩ := exists_max_image S d hs
  obtain ⟨V,hv,l⟩ := exists_min_image S d hs
  have u := (mem_powersetCard.mp hu).2
  have v := (mem_powersetCard.mp hv).2
  have M : ∀ W : Finset ι, W.card = B.card → d W ≤ d U :=
    fun W hw => m W (mem_powersetCard.mpr ⟨subset_univ _,hw⟩)
  have L : ∀ W : Finset ι, W.card = B.card → (-d) W ≤ (-d) V :=
    fun W hw => neg_le_neg (l W (mem_powersetCard.mpr ⟨subset_univ _,hw⟩))
  have a := (at_max hp u M).1
  have b := (at_max hp v L).1
  have q : lap p (-d) V = -lap p d V := by
    unfold lap
    simp_rw [Pi.neg_apply,show ∀ a b : ℝ, -a - -b = -(a-b) from fun a b => by ring, sum_neg_distrib, mul_neg, sum_neg_distrib]
  rw [q] at b
  have db : d B = 0 := by linarith [lapd U u,lapd V v]
  have z (W : Finset ι) (hw : W.card = B.card) : lap p d W = 0 := by rw [lapd W hw,db,neg_zero]
  apply sub_eq_zero.mp
  funext W
  change d W = 0
  by_cases hw : W.card = B.card
  · exact (propagate hp z W hw U u M).trans ((propagate hp z B rfl U u M).symm.trans db)
  · have g := congrFun hd W
    simpa [system,hw] using g
#print axioms system_unit
end OrderedCuts
