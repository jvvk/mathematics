import Runs
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1200000
abbrev Cuts (m : ℕ) := Finset (Fin m)
variable {m : ℕ}
def tail (U : Cuts (m+1)) : Cuts m := univ.filter fun i => i.succ ∈ U
@[simp] lemma in_tail {U : Cuts (m+1)} {i : Fin m} : i ∈ tail U ↔ i.succ ∈ U := by simp [tail]
lemma tail_ins (U : Cuts (m+1)) (i : Fin m) :
    tail (insert i.succ U) = insert i (tail U) := by ext; simp
lemma separate (U : Cuts (m+1)) : U = if 0 ∈ U then insert 0 ((tail U).map (Fin.succEmb m))
    else (tail U).map (Fin.succEmb m) := by
  ext j
  cases j using Fin.cases <;> split <;> simp_all
lemma tcard (U : Cuts (m+1)) : U.card = (tail U).card + if 0 ∈ U then 1 else 0 := by
  conv => lhs; rw [separate U]
  split <;> simp
def scan : {m : ℕ} → Cuts m → ℕ → List ℕ
  | 0, _, x => [x+1]
  | _+1, U, x => if 0 ∈ U then scan (tail U) (x+1) else (x+1)::scan (tail U) 0
def blocks (U : Cuts m) := scan U 0
def headN (U : Cuts m) := (scan U 0).headD 0
lemma scan_head (U : Cuts m) (x : ℕ) : scan U x = (x+headN U)::(scan U 0).tail := by
  induction m generalizing x with
  | zero => simp [scan,headN]
  | succ m ih =>
    unfold headN
    simp only [scan]
    split
    · rw [ih _ (x+1),ih _ 1]
      simp [add_assoc]
    · simp
lemma scan_info (U : Cuts m) (x : ℕ) :
    (scan U x).length + U.card = m+1 ∧ (scan U x).sum = x+m+1 ∧
      ∀ d ∈ scan U x, 1 ≤ d := by
  induction m generalizing x with
  | zero => simp [scan]; exact Subsingleton.elim _ _
  | succ m ih =>
    rw [tcard,scan]
    split
    · obtain ⟨a,b,c⟩ := ih (tail U) (x+1)
      exact ⟨by omega,by omega,c⟩
    · obtain ⟨a,b,c⟩ := ih (tail U) 0
      simp only [List.length_cons,List.sum_cons,List.forall_mem_cons]
      exact ⟨by omega,by omega,by omega,c⟩
lemma head_pos (U : Cuts m) : 1 ≤ headN U := by
  have h := (scan_info U 0).2.2
  rw [scan_head] at h
  exact h _ (by simp)
def initSeg (U : Cuts m) := U.filter fun i => ∀ j, j < i → j ∈ U
lemma init_succ (U : Cuts (m+1)) :
    initSeg U = if 0 ∈ U then insert 0 ((initSeg (tail U)).map (Fin.succEmb m)) else ∅ := by
  ext i
  cases i using Fin.cases with
  | zero => split <;> simp_all [initSeg]
  | succ i =>
    have hh : (∀ j, j < i.succ → j ∈ U) ↔ 0 ∈ U ∧ ∀ j, j < i → j ∈ tail U := by
      rw [Fin.forall_fin_succ]; simp
    split <;> simp_all [initSeg]
lemma head_eq (U : Cuts m) : headN U = (initSeg U).card+1 := by
  induction m with
  | zero => simp [headN,scan,initSeg]; exact Subsingleton.elim _ _
  | succ m ih =>
    rw [init_succ]
    unfold headN
    rw [scan]
    split
    · rw [scan_head,ih]
      simp [add_comm]
    · simp
lemma right_zero (U : Cuts (m+1)) : rightN U 0 = headN (tail U) := by
  have e : afterSet U 0 = (initSeg (tail U)).map (Fin.succEmb m) := by
    ext i
    cases i using Fin.cases <;> simp [after_mem,initSeg,adjacent,Fin.forall_fin_succ]
  rw [head_eq,rightN,e,card_map]
lemma right_succ (U : Cuts (m+1)) (i : Fin m) : rightN U i.succ = rightN (tail U) i := by
  have e : afterSet U i.succ = (afterSet (tail U) i).map (Fin.succEmb m) := by
    ext j
    cases j using Fin.cases <;> simp [after_mem,adjacent,Fin.forall_fin_succ]
  rw [rightN,e,card_map]; rfl
open scoped Classical
def pre (U : Cuts m) (x : ℕ) (i : Fin m) := leftN U i + if ∀ j, j < i → j ∈ U then x else 0
lemma pre_zero (U : Cuts (m+1)) (x : ℕ) : pre U x 0 = x+1 := by
  have h : beforeSet U 0 = ∅ := by ext; simp [before_mem]
  simp [pre,leftN,h,add_comm]
lemma pre_succ (U : Cuts (m+1)) (x : ℕ) (i : Fin m) :
    pre U x i.succ = pre (tail U) (if 0 ∈ U then x+1 else 0) i := by
  have h : (∀ j, j < i.succ → j ∈ U) ↔ 0 ∈ U ∧ ∀ j, j < i → j ∈ tail U := by
    rw [Fin.forall_fin_succ]; simp
  have e : beforeSet U i.succ = if 0 ∈ U ∧ ∀ j, j < i → j ∈ tail U then
      insert 0 ((beforeSet (tail U) i).map (Fin.succEmb m)) else
      (beforeSet (tail U) i).map (Fin.succEmb m) := by
    ext j
    cases j using Fin.cases <;> split <;> simp_all [before_mem,adjacent,Fin.forall_fin_succ]
  unfold pre leftN
  rw [e,if_congr h rfl rfl]
  by_cases h₀ : 0 ∈ U <;> by_cases h₁ : ∀ j, j < i → j ∈ tail U <;> simp [h₀,h₁,-in_tail]
  split <;> simp <;> omega
@[simp] lemma pre_base (U : Cuts m) (i : Fin m) : pre U 0 i = leftN U i := by simp [pre]
end OrderedCuts

