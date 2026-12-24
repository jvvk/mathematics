import SawBound.Seam
open Finset
namespace SawBound
def columns (w : List Step) (a d : ℕ) := ∑ j ∈ range d, occupancy w (a+j+1)
theorem columns_add (w : List Step) (a i j : ℕ) :
    columns w a (i+j) = columns w a i + columns w (a+i) j := by
  simp only [columns,sum_range_add,add_assoc]

theorem cost_columns {l r : Side} {d : ℕ} (b : Block l r d) :
    cost b = columns b.val (pad l) d := by
  have e := length_columns (w := b.val) (d := pad l + d + pad r)
    ⟨b.property.1,b.property.2.1⟩
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel] at e
  have et : columns b.val 0 (pad l+d+pad r) = b.val.length := by
    simpa [columns,add_comm 1] using e
  rw [columns_add,columns_add,zero_add,zero_add] at et
  have h₁ : columns b.val 0 (pad l) = l.elim 0 (fun p => p.2.2.val+3) := by
    cases l with
    | none => simp [columns,pad]
    | some p =>
      have e' : occupancy b.val 1 = p.2.2.val+3 := (b.property.2.2.1 p rfl).2
      simp [columns,pad,e']
  have h₂ : columns b.val (pad l+d) (pad r) = r.elim 0 (fun p => p.2.1.val+3) := by
    cases r with
    | none => simp [columns,pad]
    | some p =>
      have e' : occupancy b.val (pad l+d+1) = p.2.1.val+3 := (b.property.2.2.2 p rfl).2
      simp only [columns,show pad (some p) = 1 from rfl,sum_range_one,add_zero,e']
      rfl
  unfold cost
  omega

structure Preserves (k t : ℕ) (w u v : List Step) : Prop where
  left : ∀ j, 1 ≤ j → j < k → SameCut w j u j
  right : ∀ j, 1 ≤ j → j < t → SameCut w (k+j) v (1+j)
  occL : ∀ j, 1 ≤ j → j ≤ k → occupancy w j = occupancy u j
  occR : ∀ j, 1 ≤ j → j ≤ t → occupancy w (k+j) = occupancy v (1+j)

variable {l r : Side} {p : Port} {d i s : ℕ}
theorem split_cost (w : Block l r d) (u : Block l (some p) i) (v : Block (some p) r (d-i))
    (h : Preserves (pad l+i) (d-i+pad r) w.val u.val v.val) (hd : i < d) :
    cost w = cost u + cost v := by
  rw [cost_columns,cost_columns,cost_columns]
  have e := columns_add w.val (pad l) i (d-i)
  rw [Nat.add_sub_of_le hd.le] at e
  rw [e]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    exact h.occL _ (by omega) (by omega)
  · apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [add_assoc (pad l+i) j 1,add_assoc (pad (some p)) j 1]
    exact h.occR (j+1) (by omega) (by omega)

theorem splits_clean (w : Block l r d) (u : Block l (some p) i) (v : Block (some p) r (d-i))
    (h : Preserves (pad l+i) (d-i+pad r) w.val u.val v.val)
    (hd : i < d) (ht : ordered w.val (pad l+i) p) :
    clean w ↔ clean u ∧ clean v := by
  have a (j : ℕ) (hj : 1 ≤ j) (hj' : j < i) : single w j ↔ single u j := by
    unfold single
    rw [(h.left (pad l+j) (by omega) (by omega)).cross]
  have b (j : ℕ) (hj : 1 ≤ j) (hj' : j < d-i) : single w (i+j) ↔ single v j := by
    unfold single
    rw [← add_assoc,(h.right j hj (by omega)).cross]
    rfl
  constructor
  · intro he
    exact ⟨fun j j₁ j₂ q => he j j₁ (by omega) ((a j j₁ j₂).mpr q),
        fun j j₁ j₂ q => he (i+j) (by omega) (by omega) ((b j j₁ j₂).mpr q)⟩
  · rintro ⟨hu,hv⟩ j hj hj' q
    rcases lt_trichotomy j i with e|e|e
    · exact hu j hj e ((a j hj e).mp q)
    · subst j
      unfold single at q
      rw [ordered_card ht] at q
      contradiction
    · have ht' : 1 ≤ j-i := by omega
      apply hv (j-i) ht' (by omega)
      exact (b _ ht' (by omega)).mp (by rwa [Nat.add_sub_of_le e.le])

theorem splits_avoid (w : Block l r d) (u : Block l (some p) i) (v : Block (some p) r (d-i))
    (h : Preserves (pad l+i) (d-i+pad r) w.val u.val v.val) (hs : 1 ≤ s) :
    avoid s i w ↔ avoid s i u := by
  unfold avoid triple seam
  refine forall_congr' fun j => ?_
  apply imp_congr_right
  intro hj
  apply imp_congr_right
  intro hj'
  exact not_congr (exists_congr (h.left (pad l+j) (by omega) (by omega)).order)
end SawBound
