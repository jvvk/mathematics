import Positivity
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1500000

lemma diagonal_scalar {h M t D S X Y l a r : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ D) (hh : 1 ≤ h) (hm : 3*h ≤ M+1)
    (hr : 0 ≤ r) (ru : r ≤ 1/2)
    (hl : 0 < l) (ha : 0 ≤ a) (h₂ : a ≤ 2*l)
    (hn : h*a + (h-1)*(a/l)*(2/9) ≤ h+1)
    (hL : h*l ≤ S) (hX : X ≤ 2*r) (hY : Y ≤ 2/9*r) :
    t*h*(l+a*r)+(h-1)*(a/l)*(D*X+t*Y) ≤
      D*(M-h)+t*S+(h+1)*(D+t*r) := by
  have hp := sub_nonneg.mpr hh
  have hs : 0 ≤ a/l := div_nonneg ha hl.le
  have hu : a/l ≤ 2 := (div_le_iff₀ hl).mpr h₂
  have dx : (h-1)*(a/l)*X ≤ M+1 := by
    calc
      _ ≤ (h-1)*(a/l)*1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by nlinarith
  have ty : h*(l+a*r)+(h-1)*(a/l)*Y ≤ S+(h+1)*r := by
    linarith only [hL,mul_le_mul_of_nonneg_right hn hr,
      mul_le_mul_of_nonneg_left hY (mul_nonneg hp hs)]
  linarith only [mul_le_mul_of_nonneg_left dx hd,mul_le_mul_of_nonneg_left ty ht]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def delta (r : Rate ι) (T : Finset ι) (u j : ι) :=
  r (T.erase u) u - r (insert j (T.erase u)) u

lemma diagonal {r : Rate ι} {T : Finset ι} {u : ι} (hu : u ∈ T)
    {l a t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hm : 3*T.card ≤ Fintype.card ι + 1)
    (hr : 0 ≤ r (T.erase u) u) (ru : r (T.erase u) u ≤ 1/2)
    (hl : 0 < l) (ha : 0 ≤ a) (h₂ : a ≤ 2*l)
    (hn : T.card*a+(T.card-1:ℝ)*(a/l)*(2/9) ≤ T.card+1)
    (hL : T.card*l ≤ R r T) (hX : ∑ j ∈ Tᶜ, delta r T u j ≤ 2*r (T.erase u) u)
    (hY : ∑ j ∈ Tᶜ, r T j * delta r T u j ≤ 2/9*r (T.erase u) u) :
    let p := blend r t
    let h := (T.card:ℝ)
    t*h*W r l a T u + (∑ j ∈ Tᶜ, p T j * ((h-1)*ratio r l a T u j)) ≤
       h*R p T+(h+1)*p (T.erase u) u := by
  intro p h
  let D := (1-t)/2
  let M : ℝ := Fintype.card ι
  have s := diagonal_scalar (h:=h) (M:=M) ht.1
    (by unfold D; linarith [ht.2] : 0 ≤ D)
    (by unfold h; exact_mod_cast (show 1 ≤ T.card from card_pos.mpr ⟨u,hu⟩))
    (by unfold M h; exact_mod_cast hm) hr ru hl ha h₂ hn hL hX hY
  have v : R p T = D*(M-h)+t*R r T := by
    unfold R p blend
    rw [sum_add_distrib,sum_const,nsmul_eq_mul, ← mul_sum,card_compl,
      Nat.cast_sub (card_le_univ T)]
    unfold D M h
    ring
  have k : (∑ j ∈ Tᶜ, p T j * ((h-1)*ratio r l a T u j)) =
      (h-1)*R p T+(h-1)*(a/l)*(D*(∑ j ∈ Tᶜ,delta r T u j)+t*(∑ j ∈ Tᶜ,r T j*delta r T u j)) := by
    unfold R
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold ratio delta p blend D
    ring
  rw [k,v]
  change t*h*(l+a*r (T.erase u) u) + _ ≤ _+(h+1)*(D+t*r (T.erase u) u)
  linarith only [s]

lemma global_rate {r : Rate ι} (init : R r ∅ = (Fintype.card ι:ℝ)/2)
    (drop : ∀ T : Finset ι, ∀ u ∈ T, R r (T.erase u) - R r T ≤ 5/6)
    (U : Finset ι) : (Fintype.card ι:ℝ)/2-5*U.card/6 ≤ R r U := by
  induction U using Finset.induction_on with
  | empty => simp [init]
  | @insert u U hu ih =>
    have z := drop (insert u U) u (mem_insert_self ..)
    rw [erase_insert hu] at z
    rw [card_insert_of_notMem hu,Nat.cast_succ]
    linarith

#print axioms diagonal
end OrderedCuts
