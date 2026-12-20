import Mathlib
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1200000
def H (s : ℕ) : ℝ := if s = 1 then 29 else if s = 2 then 12 else if s = 3 then 2 else 0
lemma Hnn (s : ℕ) : 0 ≤ H s := by unfold H; split_ifs <;> norm_num
def D (a b : ℕ) : ℝ := ((a+b).choose a:ℝ)*(H a+H b)
def piece (x s : ℕ) := ∑ d ∈ Ico 1 (x+1), D d (s-d)
def blockD (s : ℕ) := piece (s-1) s
lemma formula {s : ℕ} (hs : 1 ≤ s) :
    blockD s = 2*∑ d ∈ Ico 1 s, (s.choose d:ℝ)*H d := by
  let f (d : ℕ) := (s.choose d:ℝ)*H d
  have sym : ∑ d ∈ Ico 1 s, f (s-d) = ∑ d ∈ Ico 1 s, f d := by
    refine sum_bij (fun d _ => s-d) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp only [mem_Ico]; intros; omega
    · simp only [mem_Ico]; intros; omega
    · simp only [mem_Ico]; intro i hi; exact ⟨s-i,by omega,by omega⟩
  rw [blockD,piece,Nat.sub_add_cancel hs,two_mul] 
  change _ = (∑ d ∈ Ico 1 s, f d) + ∑ d ∈ Ico 1 s, f d
  conv => rhs; arg 2; rw [←sym]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Ico.mp hi).2.le
  unfold D f
  rw [Nat.add_sub_of_le hi',Nat.choose_symm hi',mul_add]
lemma explicit {s : ℕ} (hs : 4 ≤ s) :
    blockD s = 2*((s:ℝ)*29+(s.choose 2:ℝ)*12+(s.choose 3:ℝ)*2) := by
  rw [formula (by omega)]
  have t : ∑ d ∈ Ico 1 s, (s.choose d:ℝ)*H d =
      ∑ d ∈ ({1,2,3} : Finset ℕ), (s.choose d:ℝ)*H d := by
    symm
    refine sum_subset (by intro i hi; simp at hi; rw [mem_Ico]; omega) ?_
    intro i _ hi
    simp at hi
    simp [H,hi.1,hi.2.1,hi.2.2]
  rw [t]
  norm_num [H,add_assoc]
lemma base_values : blockD 1 = 0 ∧ blockD 2 = 116 ∧ blockD 3 = 246 ∧ blockD 4 = 392 := by
  norm_num [blockD,piece, D,H,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,Nat.choose]
lemma step_large {s : ℕ} (hs : 4 ≤ s) : 150 ≤ blockD (s+1)-blockD s := by
  rw [explicit (by omega),explicit hs,Nat.choose_succ_succ,Nat.choose_succ_succ]
  have h : (4:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (6:ℝ) ≤ s.choose 2 := by exact_mod_cast (show 6 ≤ s.choose 2 from
    le_trans (by decide : 6 ≤ Nat.choose 4 2) (Nat.choose_le_choose 2 hs))
  simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
  linarith
lemma step_min {s : ℕ} (hs : 1 ≤ s) : 116 ≤ blockD (s+1)-blockD s := by
  obtain ⟨v,w,x,y⟩ := base_values
  by_cases h : 4 ≤ s
  · linarith [step_large h]
  interval_cases s <;> norm_num [v,w,x,y]
lemma Bgap {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : blockD a + blockD b + 116 ≤ blockD (a+b) := by
  have mono (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : blockD (i+1)-blockD i ≤ blockD (j+1)-blockD j := by
    by_cases h : 4 ≤ i
    · rw [explicit (by omega),explicit h,explicit (by omega : 4 ≤ j+1),explicit (by omega : 4 ≤ j)]
      simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
      have h₁ : (i:ℝ) ≤ j := by exact_mod_cast hij
      have h₂ : (i.choose 2:ℝ) ≤ j.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 hij
      linarith
    obtain ⟨v,w,x,y⟩ := base_values
    by_cases h' : 4 ≤ j
    · have := step_large h'
      interval_cases i <;> norm_num [v,w,x,y] <;> linarith
    interval_cases i <;> interval_cases j <;> norm_num [v,w,x,y]
  induction b, hb using Nat.le_induction with
  | base => linarith [step_min ha,base_values.1]
  | succ b hb ih =>
    rw [← Nat.add_assoc]
    linarith [mono b (a+b) hb (by omega)]
lemma Bfloor {s : ℕ} (h : 1 ≤ s) : 150*((s:ℝ)-1)-58+2*H s ≤ blockD s := by
  by_cases k : 4 ≤ s
  · induction s, k using Nat.le_induction with
    | base => norm_num [H,base_values.2.2.2]
    | succ s hs ih =>
      have : H (s+1) = 0 := by unfold H; split_ifs <;> first | rfl | omega
      rw [this,Nat.cast_succ]
      linarith [step_large hs,Hnn s,ih (by omega)]
  obtain ⟨v,w,x,_⟩ := base_values
  interval_cases s <;> norm_num [v,w,x,H]
end OrderedCuts

