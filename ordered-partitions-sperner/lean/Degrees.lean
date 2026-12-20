import Weights
import Blocks
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1200000
variable {m : ℕ}

lemma rec_sum (U : Cuts (m+1)) (f : Fin (m+1) → ℝ) :
    ∑ i ∈ U, f i = (if 0 ∈ U then f 0 else 0) + ∑ i ∈ tail U, f i.succ := by
  conv => lhs; rw [separate U]
  split
  · rw [sum_insert (by simp),sum_map]; rfl
  · simp
lemma scan_split (U : Cuts m) (x : ℕ) :
    piece x (x+headN U) + (∑ i ∈ U, D (pre U x i) (rightN U i)) =
      ((scan U x).map blockD).sum := by
  induction m generalizing x with
  | zero =>
    have e : U = ∅ := Subsingleton.elim _ _
    simp [e,scan,headN,blockD]
  | succ m ih =>
    rw [rec_sum,scan]
    simp only [pre_succ,right_succ,pre_zero,right_zero]
    by_cases h : 0 ∈ U
    · have he : headN U = 1+headN (tail U) := by
        unfold headN
        rw [scan,ite_eq_left h,scan_head]
        simp [headN]
      simp only [h,ite_true,he,←add_assoc]
      rw [←ih (tail U) (x+1)]
      unfold piece
      rw [sum_Ico_succ_top (by omega : 1 ≤ x+1),Nat.add_sub_cancel_left]
    · have he : headN U = 1 := by simp [headN,scan,h]
      have z := ih (tail U) 0
      simp [piece] at z
      simp [h,he,blockD,z]
lemma scan_join (U : Cuts m) (x : ℕ) :
    H (x+headN U) + (∑ i ∈ Uᶜ, (H (pre U x i)+H (rightN U i))) ≤
      2*((scan U x).map H).sum := by
  induction m generalizing x with
  | zero =>
    rw [show Uᶜ = ∅ from Subsingleton.elim _ _]
    simp [scan,headN]
    linarith [Hnn (x+1)]
  | succ m ih =>
    have e : tail Uᶜ = (tail U)ᶜ := by ext; simp
    rw [rec_sum,e,scan]
    simp only [pre_succ,right_succ,pre_zero,right_zero,mem_compl]
    by_cases h : 0 ∈ U
    · have he : headN U = 1+headN (tail U) := by
        unfold headN
        rw [scan,ite_eq_left h,scan_head]
        simp [headN]
      simpa [h,he,←add_assoc] using ih (tail U) (x+1)
    · have he : headN U = 1 := by simp [headN,scan,h]
      have z := ih (tail U) 0
      simp only [zero_add,pre_base] at z
      simp [h,he]
      linarith
def outD (T : Cuts m) := ∑ i ∈ T, D (leftN T i) (rightN T i)
def inD (U : Cuts m) := ∑ i ∈ Uᶜ, (H (leftN U i) + H (rightN U i))
lemma out_eq (T : Cuts m) : outD T = ((blocks T).map blockD).sum := by
  simpa [outD,piece,blocks] using scan_split T 0
lemma in_le (U : Cuts m) : inD U ≤ 2*((blocks U).map H).sum := by
  have h : H (headN U) + inD U ≤ 2*((blocks U).map H).sum := by
    simpa [inD,blocks] using scan_join U 0
  linarith [Hnn (headN U)]
lemma block_floor (xs : List ℕ) (hp : ∀ i ∈ xs, 1 ≤ i) :
    150*((xs.sum:ℝ)-xs.length)-58*xs.length+2*(xs.map H).sum ≤ (xs.map blockD).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.forall_mem_cons] at hp
    simp only [List.length_cons,List.sum_cons,List.map_cons,Nat.cast_add,Nat.cast_one]
    linarith [Bfloor hp.1,ih hp.2]
lemma positive_sum_B (xs : List ℕ) (hp : ∀ i ∈ xs, 1 ≤ i) :
    116*((xs.sum:ℝ)-xs.length) ≤ (xs.map blockD).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.forall_mem_cons] at hp
    have aux (n : ℕ) (hn : 1 ≤ n) : 116*((n:ℝ)-1) ≤ blockD n := by
      induction n,hn using Nat.le_induction with
      | base => norm_num [base_values.1]
      | succ n hn ih => rw [Nat.cast_succ]; linarith [step_min hn]
    simp only [List.length_cons,List.sum_cons,List.map_cons,Nat.cast_add,Nat.cast_one]
    linarith [aux i hp.1,ih hp.2]
lemma out_pos (T : Cuts m) (ht : 1 ≤ T.card) : 0 < outD T := by
  rw [out_eq]
  obtain ⟨a,b,c⟩ := scan_info T 0
  have h : (blocks T).length < (blocks T).sum := by unfold blocks; omega
  exact lt_of_lt_of_le (mul_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast h)))
    (positive_sum_B _ c)
lemma compare_deg (U : Cuts m) (h : 29*(m-1) ≤ 104*U.card) (j : Fin m) (hj : j ∉ U) :
    inD U ≤ outD (insert j U) := by
  have gap : ((blocks U).map blockD).sum + 116 ≤ outD (insert j U) := by
    obtain ⟨P,S,hp,hs⟩ := merge U j hj
    rw [out_eq,hp,hs]
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    linarith [Bgap (left_pos U j) (right_pos U j)]
  have len : 58*(blocks U).length ≤ 150*((blocks U).sum-(blocks U).length)+116 := by
    unfold blocks; have ⟨a,b,_⟩ := scan_info U 0; omega
  have le : 58*((blocks U).length:ℝ) + 150*(blocks U).length ≤ 150*((blocks U).sum:ℝ)+116 := by
    exact_mod_cast (show 58*(blocks U).length+150*(blocks U).length ≤ 150*(blocks U).sum+116 by
      unfold blocks at *; have ⟨a,b,_⟩ := scan_info U 0; omega)
  linarith [in_le U,block_floor (blocks U) (scan_info U 0).2.2]
end OrderedCuts

