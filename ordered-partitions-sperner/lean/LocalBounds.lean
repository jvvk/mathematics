import Incidence
import Maximum
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1800000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def W (r : Rate ι) (L s : ℝ) (T : Finset ι) (u : ι) := L + s*r (T.erase u) u
def ratio (r : Rate ι) (L s : ℝ) (T : Finset ι) (u j : ι) :=
  1 + s/L * (r (T.erase u) u - r (insert j (T.erase u)) u)

structure Bounds (r : Rate ι) (k : ℕ) (L s c₀ q : ℝ) : Prop where
  lpos : 0 < L
  sn : 0 ≤ s
  cp : 0 < c₀
  qn : 0 ≤ q
  pos : ∀ U j, j ∉ U → 0 < r U j
  half : ∀ U j, j ∉ U → r U j ≤ 1/2
  anti : ∀ U V j, U ⊆ V → j ∉ V → r V j ≤ r U j
  floorR : ∀ U : Finset ι, U.card = k → ((k:ℝ)+1)*c₀ ≤ R r U
  cost : ∀ T : Finset ι, T.card = k+1 → ∀ u ∈ T,
    (∑ j ∈ Tᶜ, (r (T.erase u) j - r T j)/(L + s*r (T.erase u) j)) ≤ q
  diag : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ T : Finset ι, T.card = k+1 → ∀ u ∈ T,
    let p := blend r t
    let h := (T.card:ℝ)
    t*h*W r L s T u + (∑ j ∈ Tᶜ, p T j * ((h-1)*ratio r L s T u j)) ≤
       h*R p T+(h+1)*p (T.erase u) u
  test : q * (1+(1+1/((k:ℝ)+1))*(1+1/(2*c₀))) < 1

variable {r : Rate ι} {L s c₀ q t M : ℝ} {k : ℕ} {f : Pot ι}
variable (H : Bounds r k L s c₀ q)
include H
lemma wpos (T : Finset ι) (u : ι) : 0 < W r L s T u :=
  add_pos_of_pos_of_nonneg H.lpos (mul_nonneg H.sn (H.pos _ _ (notMem_erase _ _)).le)

lemma blend_bounds (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset ι) (j : ι) (hj : j ∉ U) :
    r U j ≤ blend r t U j ∧ blend r t U j ≤ 1/2 := by
  unfold blend
  constructor <;> nlinarith [ht.1,ht.2,H.half U j hj]

def Good (k : ℕ) (f : Pot ι) := ∀ T : Finset ι, T.card = k+1 → ∀ u ∈ T, 0 ≤ row f T u
def Maxed (r : Rate ι) (k : ℕ) (L s : ℝ) (f : Pot ι) (M : ℝ) :=
  ∀ T : Finset ι, T.card = k+1 → ∀ u ∈ T, W r L s T u * row f T u ≤ M

lemma sides (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : Good k f) (hm : Maxed r k L s f M)
    {T : Finset ι} (hc : T.card = k+1) {u : ι} (hu : u ∈ T) (mp : 0 ≤ M) :
    0 ≤ exterior (blend r t) f T u ∧ exterior (blend r t) f T u ≤ t*q*M := by
  let U := T.erase u
  have a (j) (hj : j ∈ Tᶜ) : j ∉ U := fun he => mem_compl.mp hj (mem_of_mem_erase he)
  have b (j) (hj : j ∈ Tᶜ) : (insert j U).card = k+1 := by
    rw [card_insert_of_notMem (a j hj),card_erase_add_one hu,hc]
  have d (j) (hj : j ∈ Tᶜ) : 0 ≤ r U j - r T j :=
    sub_nonneg.mpr (H.anti _ _ _ (erase_subset _ _) (mem_compl.mp hj))
  have e (j) : blend r t U j - blend r t T j = t*(r U j-r T j) := by unfold blend; ring
  unfold exterior
  change 0 ≤ (∑ j ∈ Tᶜ,(blend r t U j - blend r t T j)*row f (insert j U) j) ∧
    (∑ j ∈ Tᶜ,(blend r t U j - blend r t T j)*row f (insert j U) j) ≤ _
  simp_rw [e]
  constructor
  · exact sum_nonneg fun j hj => mul_nonneg (mul_nonneg ht.1 (d j hj))
      (hx _ (b j hj) _ (mem_insert_self ..))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H.cost _ hc u hu) ht.1) mp)
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun j hj => ?_
    have z := hm _ (b j hj) j (mem_insert_self ..)
    have hp := wpos H (insert j U) j
    unfold W at z hp
    rw [erase_insert (a j hj)] at z hp
    change _ ≤ t*((r U j - r T j)/(L+s*r U j))*M
    rw [mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ hp]
    exact (by convert mul_le_mul_of_nonneg_left z (mul_nonneg ht.1 (d j hj)) using 1; ring)

lemma lost_bounds (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : Good k f) (hm : Maxed r k L s f M)
    {T : Finset ι} (hc : T.card = k+1) (mp : 0 ≤ M) :
    0 ≤ ∑ u ∈ T, lost (blend r t) f T u ∧
    ∑ u ∈ T, lost (blend r t) f T u ≤ (T.card:ℝ)/2 + T.card*(t*q*M) := by
  constructor
  · refine sum_nonneg fun i hi => add_nonneg (mul_nonneg ?_ (hx T hc i hi)) (sides H ht hx hm hc hi mp).1
    exact (H.pos _ _ (notMem_erase _ _)).le.trans (blend_bounds H ht _ _ (notMem_erase _ _)).1
  · have h (i) (hi : i ∈ T) : lost (blend r t) f T i ≤ 1/2*row f T i+t*q*M :=
      add_le_add (mul_le_mul_of_nonneg_right (blend_bounds H ht _ _ (notMem_erase _ _)).2
        (hx T hc i hi)) (sides H ht hx hm hc hi mp).2
    refine (sum_le_sum h).trans ?_
    rw [sum_add_distrib,← mul_sum,rowsum,sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

lemma neighbour (hx : Good k f) (hm : Maxed r k L s f M)
    {T : Finset ι} (hc : T.card = k+1) {u : ι} (hu : u ∈ T)
    (hm' : W r L s T u * row f T u = M)
    {j : ι} (hj : j ∈ Tᶜ) {i : ι} (hi : i ∈ T.erase u) :
    row f (insert j (T.erase i)) u ≤ ratio r L s T u j * row f T u := by
  have hju : j ≠ u := fun e => mem_compl.mp hj (e.symm ▸ hu)
  have hji : j ≠ i := fun e => mem_compl.mp hj (e.symm ▸ mem_of_mem_erase hi)
  have hcard : (insert j (T.erase i)).card = k+1 := by
    rw [← erase_insert_of_ne hji,swap_card (mem_of_mem_erase hi) (mem_compl.mp hj),hc]
  have hu' : u ∈ insert j (T.erase i) :=
    mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,hu⟩)
  have b := hm _ hcard u hu'
  rw [← hm'] at b
  let V := insert j (T.erase u)
  have h : u ∉ V := by simp [V,hju.symm]
  have a : r V u ≤ r (T.erase u) u := H.anti _ _ _ (subset_insert _ _) h
  have d : r V u ≤ r ((insert j (T.erase i)).erase u) u := by
    apply H.anti _ _ _ _ h
    rw [erase_insert_of_ne hju,erase_right_comm]
    exact insert_subset_insert j (erase_subset _ _)
  have e : 0 < L + s*r V u := add_pos_of_pos_of_nonneg H.lpos (mul_nonneg H.sn (H.pos _ _ h).le)
  apply le_of_mul_le_mul_left _ e
  have low : L+s*r V u ≤ W r L s (insert j (T.erase i)) u :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left d H.sn)
  refine ((mul_le_mul_of_nonneg_right low (hx _ hcard _ hu')).trans b).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hx _ hc _ hu)
  have ep : L ≤ L+s*r V u := le_add_of_nonneg_right (mul_nonneg H.sn (H.pos _ _ h).le)
  have dp := mul_nonneg (div_nonneg H.sn H.lpos.le) (sub_nonneg.mpr a)
  have aux := mul_le_mul_of_nonneg_right ep dp
  rw [← mul_assoc,mul_div_cancel₀ _ H.lpos.ne'] at aux
  unfold ratio W
  unfold V at aux
  linarith only [aux]
def incoming (p : Rate ι) (f : Pot ι) (T : Finset ι) (u : ι) :=
  ∑ j ∈ Tᶜ, p T j * ∑ i ∈ T.erase u, row f (insert j (T.erase i)) u

lemma in_pos (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : Good k f)
    {T : Finset ι} (hc : T.card = k+1) {u : ι} (hu : u ∈ T) :
    0 ≤ incoming (blend r t) f T u := by
  refine sum_nonneg fun j hj => mul_nonneg
    ((H.pos T j (mem_compl.mp hj)).le.trans (blend_bounds H ht T j (mem_compl.mp hj)).1)
    (sum_nonneg fun i hi => hx _ ?_ _ ?_)
  · have hji : j ≠ i := fun e => mem_compl.mp hj (e.symm ▸ mem_of_mem_erase hi)
    rw [← erase_insert_of_ne hji,swap_card (mem_of_mem_erase hi) (mem_compl.mp hj),hc]
  · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,hu⟩)

lemma outward (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : Good k f) (hm : Maxed r k L s f M)
    {T : Finset ι} (hc : T.card = k+1) {u : ι} (hu : u ∈ T)
    (hm' : W r L s T u * row f T u = M) :
    let p := blend r t
    t*T.card*M + incoming p f T u ≤
       (T.card*R p T+((T.card:ℝ)+1)*p (T.erase u) u)*row f T u := by
  intro p
  have d := mul_le_mul_of_nonneg_right (H.diag t ht T hc u hu) (hx T hc u hu)
  rw [add_mul,mul_assoc (t * (T.card:ℝ)),hm',sum_mul] at d
  refine le_trans (add_le_add le_rfl ?_) d
  refine sum_le_sum fun j hj => ?_
  rw [mul_assoc (blend r t T j),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((H.pos T j (mem_compl.mp hj)).le.trans
    (blend_bounds H ht T j (mem_compl.mp hj)).1)
  have h := sum_le_sum (fun i hi => neighbour H hx hm hc hu hm' hj hi)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hu,Nat.cast_sub (card_pos.mpr ⟨u,hu⟩),Nat.cast_one] at h
  exact h
#print axioms outward
end OrderedCuts
