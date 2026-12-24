import SawBound.Single
open Finset
namespace SawBound

def rows (w : List Step) (k : ℕ) :=
  ((crossSet w k).sort (· ≤ ·)).map fun j => (endPt (w.take j)).2

theorem rows_length (w : List Step) (k : ℕ) :
    (rows w k).length = crossings w k := by simp [rows,crossings]

theorem ordered_card {w : List Step} {k : ℕ} {p : Port} (h : ordered w k p) :
    crossings w k = 3 := by
  obtain ⟨y,hy⟩ := h
  rw [← rows_length,rows,hy]
  rfl

theorem ordered_unique {w : List Step} {k : ℕ} {p q : Port}
    (h : ordered w k p) (h' : ordered w k q) : p = q := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  have e := ha.symm.trans hb
  rcases p with ⟨_|_,i,j⟩ <;> rcases q with ⟨_|_,u,v⟩ <;>
    simp [jump] at e ⊢ <;> omega

def SameCut (w : List Step) (i : ℕ) (u : List Step) (j : ℕ) :=
  ∃ y : ℤ, rows w i = (rows u j).map (y + ·)

theorem SameCut.cross {w u : List Step} {i j : ℕ} (h : SameCut w i u j) :
    crossings w i = crossings u j := by
  obtain ⟨y,hy⟩ := h
  rw [← rows_length,← rows_length,hy,List.length_map]

theorem SameCut.order {w u : List Step} {i j : ℕ} (h : SameCut w i u j) (p : Port) :
    ordered w i p ↔ ordered u j p := by
  obtain ⟨t,ht⟩ := h
  change (∃ y, rows w i = [y,y+jump p.1 p.2.1,y+jump p.1 p.2.1+jump p.1 p.2.2]) ↔
    (∃ y, rows u j = [y,y+jump p.1 p.2.1,y+jump p.1 p.2.1+jump p.1 p.2.2])
  rw [ht]
  constructor
  · rintro ⟨y,h⟩
    have e := congrArg (List.map (fun b => b-t)) h
    simp [List.map_map,Function.comp_def] at e
    refine ⟨y-t,?_⟩
    rw [e]
    congr 2 <;> abel
  · rintro ⟨y,h⟩
    exact ⟨t+y, by simp [h,add_assoc]⟩

-- The local geometric problem. There are no constraints at other cuts,
-- no search windows, and no weights in this statement.
def Plain (d : ℕ) (w : List Step) := IsBridge w ∧ endX w = d
abbrev Whole (k t : ℕ) (p : Port) :=
  {w // Plain (k+t) w ∧ ordered w k p}
abbrev LeftHalf (k : ℕ) (p : Port) :=
  {w // Plain (k+1) w ∧ cap w k (k+1) p p.2.1}
abbrev RightHalf (t : ℕ) (p : Port) :=
  {w // Plain (1+t) w ∧ cap w 1 1 p p.2.2}

def PlainSplice : Prop := ∀ k t : ℕ, 1 ≤ k → 1 ≤ t → ∀ p : Port,
  ∃ e : Whole k t p ≃ LeftHalf k p × RightHalf t p, ∀ w,
    (∀ j, 1 ≤ j → j < k → SameCut w.val j (e w).1.val j) ∧
    (∀ j, 1 ≤ j → j < t → SameCut w.val (k+j) (e w).2.val (1+j)) ∧
    (∀ j, 1 ≤ j → j ≤ k → occupancy w.val j = occupancy (e w).1.val j) ∧
    (∀ j, 1 ≤ j → j ≤ t → occupancy w.val (k+j) = occupancy (e w).2.val (1+j))

theorem length_columns {w : List Step} {d : ℕ} (h : Plain d w) :
    (∑ i ∈ Ico 1 (d+1), occupancy w i) = w.length := by
  let f := fun p : ℤ × ℤ => p.1.toNat
  let s := (path w).tail.toFinset
  have hs : (path w).tail.Nodup := List.Nodup.sublist (List.tail_sublist _) h.1.2.1
  have e (j : ℕ) : occupancy w j = (s.filter (fun p => f p = j)).card := by
    unfold occupancy
    rw [← List.toFinset_card_of_nodup (hs.filter _)]
    apply congrArg Finset.card
    ext p
    simp only [s, List.mem_toFinset,List.mem_filter,Finset.mem_filter,beq_iff_eq]
    apply and_congr_right
    intro hp
    have := (h.1.2.2 _ hp).1
    unfold f
    omega
  have maps : ∀ p ∈ s, f p ∈ Ico 1 (d+1) := by
    intro p hp
    have a := h.1.2.2 p (List.mem_toFinset.mp hp)
    rw [h.2] at a
    rw [mem_Ico]
    unfold f
    omega
  simp only [e]
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem maps]
  simp [s,List.toFinset_card_of_nodup hs,path_length]
end SawBound
