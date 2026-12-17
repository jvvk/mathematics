import Orbit84
import Norm84
import Detect84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem stable_rot_all {m : ℕ} {A : Sub (m+1)} (h : Stable A (finRotate (m+1))) :
    ∀ x : Fin (m+1), x ∈ A ↔ 0 ∈ A := by
  intro x
  induction x using Fin.induction with
  | zero => exact Iff.rfl
  | succ i ih =>
    have h1 := (stable_iff A _).1 h i.castSucc
    rw [show finRotate (m+1) i.castSucc = i.succ from finRotate_of_lt i.isLt] at h1
    exact h1.trans ih

theorem chi_rot {k : ℕ} (h0 : 0 < k) (hk : k < n) : chi k (finRotate n) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold chi
  apply Finset.sum_eq_zero
  intro A hA
  rw [mem_sets] at hA
  unfold valS
  rw [dite_eq_right]
  intro hs
  have key := stable_rot_all hs
  by_cases h0A : (0 : Fin (m+1)) ∈ A
  · have : A = univ := eq_univ_of_forall fun x => (key x).2 h0A
    rw [this, card_univ, Fintype.card_fin] at hA
    omega
  · have : A = ∅ := eq_empty_of_forall_notMem fun x hx => h0A ((key x).1 hx)
    rw [this, card_empty] at hA
    omega

theorem hook_rot {k : ℕ} (hk : k < n) : hook n k (finRotate n) = (-1:ℚ)^k := by
  induction k with
  | zero => simp [hook, chi_zero]
  | succ k ih =>
    show chi (k+1) (finRotate n) - hook n k (finRotate n) = _
    rw [chi_rot (Nat.succ_pos k) hk, ih (by omega)]
    ring

theorem detect_rot (n : ℕ) : detector (finRotate n) = (n : ℚ) := by
  unfold detector
  have : ∀ k ∈ range n, (-1:ℚ)^k * hook n k (finRotate n) = 1 := fun k hk => by
    rw [hook_rot (mem_range.1 hk), ← mul_pow]; norm_num
  rw [sum_congr rfl this]
  simp

theorem tally_rot (hn : 0 < n) : tally (finRotate n) = (n : ℚ) := by
  have h1 : tally (finRotate n) = (Nat.card (Subgroup.centralizer {finRotate n}) : ℚ) := by
    unfold tally
    rw [Finset.sum_boole]
    have : (univ.filter fun u : G n => cg u (finRotate n) = finRotate n).card
        = Nat.card (Subgroup.centralizer {finRotate n}) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext u
      simp [cg, Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
    rw [this]
  rw [h1]
  by_cases h : n = 1
  · subst h
    have : finRotate 1 = 1 := Subsingleton.elim _ _
    rw [this, Equiv.Perm.nat_card_centralizer]
    simp
  · have h2 : 2 ≤ n := by omega
    rw [Equiv.Perm.nat_card_centralizer, cycleType_finRotate_of_le h2]
    simp

end Long
