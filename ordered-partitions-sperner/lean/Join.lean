import Shape
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1500000
variable {n k m d : ℕ}
def joins (s : Shape n k) (t : Shape n (k+1)) :=
    0 < wt s ∧ 0 < wt t ∧ ∃ g : Fin (k+1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
lemma val_at (s : Shape n k) (i : Fin k) : (vals s)[i.val]? = some (s i).val := by
  rw [List.getElem?_eq_getElem (by simp [vals])]
  simp [vals]
lemma consecutive {s : Shape n k} {t : Shape n (k+1)} {P S : List ℕ} {a b : ℕ}
    (hs : vals s = P ++ (a+b)::S) (ht : vals t = P ++ a::b::S)
    (ws : 0 < wt s) (wt' : 0 < wt t) : joins s t := by
  have h : P.length < k := by
    have := congrArg List.length hs
    simp [vals] at this; omega
  let g (j : Fin (k+1)) : Fin k := ⟨if j.val ≤ P.length then j.val else j.val-1,by split <;> omega⟩
  have eg (j : Fin (k+1)) (i : Fin k) : g j = i ↔
      (if j.val ≤ P.length then j.val else j.val-1) = i.val := Fin.ext_iff
  refine ⟨ws,wt',g,?_,?_,?_⟩
  · intro i j hij
    change (g i).val ≤ (g j).val
    simp only [g]; split_ifs <;> omega
  · intro i
    by_cases hh : i.val ≤ P.length
    · exact ⟨i.castSucc,(eg _ _).mpr (by simp [hh])⟩
    · exact ⟨i.succ,(eg _ _).mpr (by simp only [Fin.val_succ]; split <;> omega)⟩
  intro i
  have si := val_at s i
  rw [hs] at si
  rcases lt_trichotomy i.val P.length with h₁|h₁|h₁
  · have e : univ.filter (fun j => g j = i) = {i.castSucc} := by
      ext j; simp only [mem_filter,mem_univ,true_and,eg,mem_singleton,Fin.ext_iff,Fin.val_castSucc]
      split <;> omega
    rw [e,sum_singleton]
    have tj := val_at t i.castSucc
    rw [ht,Fin.val_castSucc,List.getElem?_append_left h₁] at tj
    rw [List.getElem?_append_left h₁] at si
    exact Option.some.inj (si.symm.trans tj)
  · have e : univ.filter (fun j => g j = i) = {i.castSucc,i.succ} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,eg,mem_insert,mem_singleton,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
      split <;> omega
    rw [e,sum_insert (by simp [Fin.ext_iff]),sum_singleton]
    have tj := val_at t i.castSucc
    have tk := val_at t i.succ
    rw [ht,Fin.val_castSucc,h₁,List.getElem?_append_right (by omega)] at tj
    rw [ht,Fin.val_succ,h₁,List.getElem?_append_right (by omega)] at tk
    rw [h₁,List.getElem?_append_right (by omega)] at si
    simp at si tj tk
    omega
  · have e : univ.filter (fun j => g j = i) = {i.succ} := by
      ext j; simp only [mem_filter,mem_univ,true_and,eg,mem_singleton,Fin.ext_iff,Fin.val_succ]
      split <;> omega
    rw [e,sum_singleton]
    have tj := val_at t i.succ
    rw [ht,Fin.val_succ,List.getElem?_append_right (by omega),
      show i.val + 1 - P.length = (i.val - P.length)+1 by omega,List.getElem?_cons_succ] at tj
    rw [List.getElem?_append_right h₁.le] at si
    rw [show i.val-P.length = (i.val-P.length-1)+1 by omega,List.getElem?_cons_succ] at si tj
    exact Option.some.inj (si.symm.trans tj)
lemma pack_join (hk : k+d=m) (T : Cuts m) (hc : T.card = d+1) (i : Fin m) (hi : i ∈ T) :
    joins (pack k T) (pack (k+1) (T.erase i)) := by
  have a : (blocks T).length = k := by have := len T; omega
  have b : (blocks (T.erase i)).length = k+1 := by
    have := len (T.erase i); have := card_erase_add_one hi; omega
  obtain ⟨P,S,hp,hs⟩ := merge (T.erase i) i (notMem_erase _ _)
  rw [insert_erase hi] at hs
  exact consecutive ((unpack a).trans hs) ((unpack b).trans hp)
    (by rw [wt_pack a]; exact mass_pos _) (by rw [wt_pack b]; exact mass_pos _)
end OrderedCuts

