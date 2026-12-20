import Push
open Finset OMA.R_mo_515645_R1 OMA.S_mo_515645
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 2000000
lemma pushed {n k : ℕ} (hk : k < n) : Pushed n k := by
  cases n with
  | zero => omega
  | succ m =>
    by_cases e : k = 0
    · subst k
      refine ⟨fun _ _ => 0,by intros; exact le_rfl,fun _ _ h => ((lt_irrefl (0:ℝ)) h).elim,
        Or.inl ⟨?_,?_⟩⟩
      · intro s; simp [wt]
      · intro t; rw [sum_const_zero]; unfold wt; positivity
    · exact push_plan (d:=m-k) (by omega) (all_plans (by omega))
lemma saturate {α β : Type} [Fintype α] [Fintype β] {a : α → ℝ} {b : β → ℝ}
    (h : ∑ i, a i ≤ ∑ j, b j) {F : α → β → ℝ}
    (hr : ∀ i, ∑ j, F i j ≤ a i) (hc : ∀ j, ∑ i, F i j = b j) (i : α) :
    ∑ j, F i j = a i := by
  by_contra he
  have ht := sum_lt_sum (s:=univ) (fun i _ => hr i) ⟨i,mem_univ _,lt_of_le_of_ne (hr i) he⟩
  rw [sum_comm] at ht
  simp_rw [hc] at ht
  exact h.not_gt ht
theorem forward : H1 := by
  intro n k hk h
  obtain ⟨F,nn,ok,alt⟩ := pushed hk
  refine ⟨F,nn,ok,?_⟩
  change (∀ i, ∑ j, F i j = wt i) ∧ (∀ j, ∑ i, F i j ≤ wt j)
  rcases alt with u|⟨hr,hc⟩
  · exact u
  · exact ⟨saturate (by rw [total_wt,total_wt]; exact_mod_cast h) hr hc,fun j => (hc j).le⟩
theorem backward : H2 := by
  intro n k hk h
  obtain ⟨F,nn,ok,alt⟩ := pushed hk
  refine ⟨fun t s => F s t,fun i j => nn j i,fun i j => ok j i,?_⟩
  change (∀ j, ∑ i, F i j = wt j) ∧ (∀ i, ∑ j, F i j ≤ wt i)
  rcases alt with ⟨hr,hc⟩|⟨hr,hc⟩
  · exact ⟨saturate (F:=fun t s => F s t)
      (by rw [total_wt,total_wt]; exact_mod_cast h) hc hr,fun i => (hr i).le⟩
  · exact ⟨hc,hr⟩
end OrderedCuts

namespace OMA.S_mo_515645

/-- Sperner's property for the ordered partitions of a finite nonempty set. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ A : Finset (OrderedPartition n),
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Refines x y) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ A.card ≤ k.factorial * Nat.stirlingSecond n k :=
  OMA.R_mo_515645_R1.main OrderedCuts.forward OrderedCuts.backward

#print axioms OMA.S_mo_515645.main
end OMA.S_mo_515645

#print OMA.S_mo_515645.main
