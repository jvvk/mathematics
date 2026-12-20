import Balance
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1400000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma switch (f : Pot ι) {T : Finset ι} {u j : ι} (hu : u ∈ T) (hj : j ∉ T) :
    let X := fun v => row f (insert j (T.erase v)) j
    (T.card:ℝ)*X u - ∑ v ∈ T, X v = (T.card:ℝ)*row f T u -
      (∑ i ∈ T.erase u, row f (insert j (T.erase i)) u) - X u := by
  intro X
  let P := fun i k => if i=k then (0:ℝ) else f (insert j ((T.erase i).erase k))
  let v := fun i => f (T.erase i)
  let B := fun i => v i + ∑ k ∈ T, P i k
  let h := (T.card : ℝ)
  have car (i) (hi : i ∈ T) : ((insert j (T.erase i)).card : ℝ) = h := by
    have hji : j ∉ T.erase i := fun hj' => hj (mem_of_mem_erase hj')
    rw [card_insert_of_notMem hji, card_erase_add_one hi]
  have links (i) (hi : i ∈ T) :
      ∑ k ∈ insert j (T.erase i), f ((insert j (T.erase i)).erase k) = B i := by
    have hji : j ∉ T.erase i := fun hj' => hj (mem_of_mem_erase hj')
    rw [sum_insert hji,erase_insert hji]
    unfold B v
    congr 1
    rw [← sum_erase_add _ _ hi,show P i i = 0 by simp [P],add_zero]
    refine sum_congr rfl fun k hk => ?_
    have hki := (mem_erase.mp hk).1
    have hjk : j ≠ k := fun e => hj (e.symm ▸ mem_of_mem_erase hk)
    simp [P, Ne.symm hki,erase_insert_of_ne hjk]
  have Xeq (i) (hi : i ∈ T) : X i = 1 + h*v i - B i := by
    have hji : j ∉ T.erase i := fun hj' => hj (mem_of_mem_erase hj')
    unfold X row v
    rw [links i hi,car i hi,erase_insert hji]
  have Yeq (i) (hi : i ∈ T.erase u) :
      row f (insert j (T.erase i)) u = 1+h*P i u-B i := by
    have hit := mem_of_mem_erase hi
    have hju : j ≠ u := fun e => hj (e.symm ▸ hu)
    unfold row
    rw [links i hit,car i hit,erase_insert_of_ne hju]
    simp [P,(mem_erase.mp hi).1]
  have symm : (∑ i ∈ T, P i u) = ∑ i ∈ T, P u i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases q : i = u
    · rw [q]
    simp [P,q,Ne.symm q,erase_right_comm]
  rw [sum_congr rfl Xeq,sum_congr rfl Yeq,Xeq u hu,sum_erase_eq_sub hu,
    show P u u = 0 by simp [P]]
  change h*_ - _ = h*(1+h*v u-∑ i ∈ T,v i) - _ - _
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,
      sum_add_distrib,sum_add_distrib,← mul_sum,symm,sum_const,nsmul_eq_mul]
  unfold B h
  ring

def exterior (p : Rate ι) (f : Pot ι) (T : Finset ι) (u : ι) :=
  ∑ j ∈ Tᶜ, (p (T.erase u) j - p T j)*row f (insert j (T.erase u)) j
def lost (p : Rate ι) (f : Pot ι) (T : Finset ι) (u : ι) :=
  p (T.erase u) u * row f T u + exterior p f T u

theorem local_equation {p : Rate ι} {B T : Finset ι} (hp : live B.card p)
    (ht : T.card = B.card + 1) {u : ι} (hu : u ∈ T) :
    let f := solve p B
    let h := (T.card:ℝ)
    (h*R p T + (h+1)*p (T.erase u) u) * row f T u =
      (∑ j ∈ Tᶜ, p T j * ∑ i ∈ T.erase u, row f (insert j (T.erase i)) u)
      + (-f B) + (∑ v ∈ T, lost p f T v) - (h+1)*exterior p f T u := by
  intro f h
  let X := fun j v => row f (insert j (T.erase v)) j
  let Y := fun j => ∑ i ∈ T.erase u, row f (insert j (T.erase i)) u
  have col (v) (hv : v ∈ T) : ∑ j ∈ Tᶜ, p T j * X j v = -f B - lost p f T v := by
    have e : (T.erase v)ᶜ = insert v Tᶜ := by ext i; simp
    have z := balance hp (T.erase v) (by rw [card_erase_of_mem hv,ht,Nat.add_sub_cancel])
    rw [e,sum_insert (by simp [hv]),insert_erase hv] at z
    unfold lost exterior
    simp_rw [sub_mul,sum_sub_distrib]
    unfold X f
    linarith
  have W : (∑ j ∈ Tᶜ, (h*(p T j * X j u) - ∑ i ∈ T, p T j * X j i)) =
      ∑ j ∈ Tᶜ, (p T j * (h * row f T u) - p T j * Y j - p T j * X j u) := by
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum]
    have sw := switch f hu (mem_compl.mp hj)
    change h*X j u - (∑ i ∈ T, X j i) = h*row f T u - Y j - X j u at sw
    linear_combination p T j * sw
  simp only [sum_sub_distrib] at W
  rw [← mul_sum,sum_comm, ← sum_mul,col u hu,sum_congr rfl col, sum_sub_distrib,
      sum_const,nsmul_eq_mul] at W
  change (h*(∑ j ∈ Tᶜ, p T j) + _)*_ = (∑ j ∈ Tᶜ, p T j * Y j) + _ + _ - _
  have loss_eq : lost p f T u = p (T.erase u) u * row f T u + exterior p f T u := rfl
  rw [loss_eq] at W
  unfold h at *
  linear_combination -W
#print axioms local_equation
end OrderedCuts
