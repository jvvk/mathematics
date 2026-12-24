import SawBound.PairBounds
open Finset
noncomputable section
namespace SawBound
open Pack

theorem ComputedFacts.transport (h : ComputedFacts) {j d : ℕ} {w : Vec Port}
    (hj : j ∈ range 22) (hd : d ∈ Ico 1 (stop j+1)) (hw : Bounds (vec j) w) :
    Bounds (imageT j d) (act (T X d) w) := by
  obtain ⟨ha,ht,hc,test⟩ := transport_ok j hj d hd
  have h10 : d ≤ 10 := by
    simp only [mem_Ico,stop] at hd
    split at hd <;> omega
  have mem (i) (hi : i ∈ Ico 1 d) : i ∈ Ico 1 18 ∧ d-i ∈ Ico 1 18 := by
    simp only [mem_Ico] at hi ⊢
    omega
  refine cut_bounds (s := Ico 1 d) (c := coeff j) (b := fun k => halfC (d-k))
    (B := fun i => C X (d-i)) (C := fun i => dot w (suffixMass X i))
    ?_ ha ht hc ?_ test (h.images hj hd hw)
    (fun i hi => h.rounded hj hw (mem i hi).1)
    (fun i hi => h.halves (mem i hi).2) (transfer_two X d w)
  · rw [Nat.card_Ico]; omega
  · exact fun i hi => (widths_ok _ (mem i hi).2).2.2.2.1

theorem ComputedFacts.kernelVec (h : ComputedFacts) {d : ℕ} (hd : d ∈ Ico 1 11) :
    Bounds (vec d) (act (K X d) (trial u)) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have h0 : 0 ∈ range 22 := by decide
    have ht : d ∈ Ico 1 (stop 0+1) := hd
    have h11 := (mem_Ico.mp hd).2
    have mem (i) (hi : i ∈ Ico 1 d) : i ∈ range 22 ∧ d-i ∈ Ico 1 (stop i+1) := by
      simp only [mem_Ico,mem_range,stop] at hi ⊢
      rw [ite_eq_left (by omega)]
      omega
    refine plain_bounds (s := Ico 1 d) (b := fun i => imageT i (d-i))
      (B := fun i => act (T X (d-i)) (act (K X i) (trial u)))
      ?_ (transport_ok 0 h0 d ht).2.1 (vec_ok d (mem_range.mpr (by omega))) ?_
      (distances_ok d hd).1 (h.transport h0 ht trial_bounds) ?_ (transfer_three X d (trial u))
    · rw [Nat.card_Ico]; omega
    · exact fun i hi => (transport_ok i (mem i hi).1 _ (mem i hi).2).2.1
    · intro i hi
      obtain ⟨a,b⟩ := mem_Ico.mp hi
      exact h.transport (mem i hi).1 (mem i hi).2 (ih i b (mem_Ico.mpr ⟨a,by omega⟩))

theorem ComputedFacts.sourceVec (h : ComputedFacts) {d : ℕ} (hd : d ∈ Ico 7 18) :
    Bounds (vec (d+4)) (V X d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨a,b⟩ := mem_Ico.mp hd
    have h17 : d ∈ Ico 1 18 := mem_Ico.mpr ⟨by omega,b⟩
    have mem (i) (hi : i ∈ Ico 7 d) : i+4 ∈ range 22 ∧ d-i ∈ Ico 1 (stop (i+4)+1) := by
      simp only [mem_Ico,mem_range,stop] at hi ⊢
      rw [ite_eq_right (by omega)]
      omega
    refine plain_bounds (s := Ico 7 d) (b := fun i => imageT (i+4) (d-i))
      (B := fun i => act (T X (d-i)) (V X i))
      ?_ (widths_ok d h17).2.2.2.2.1 (vec_ok (d+4) (mem_range.mpr (by omega))) ?_
      (starts_ok d hd).1 (h.freeF h17) ?_ (eq4 seamCuts X d)
    · rw [Nat.card_Ico]; omega
    · exact fun i hi => (transport_ok _ (mem i hi).1 _ (mem i hi).2).2.1
    · intro i hi
      obtain ⟨c,e⟩ := mem_Ico.mp hi
      exact h.transport (mem i hi).1 (mem i hi).2 (ih i e (mem_Ico.mpr ⟨c,by omega⟩))
end SawBound
