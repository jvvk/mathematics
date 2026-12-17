import Orbit84
import Witness84
import Chi84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem gram_split {k : ℕ} :
    Total (sets n (k+1) ×ˢ sets n (k+1)) =
      Total (slice n (k+1) (k+1) 0 0) + Total (slice n (k+1) (k+1) 1 1) := by
  unfold Total slice
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨A, B⟩ hp
  simp only [mem_product, mem_sets] at hp
  have hc : (A \ B).card = (B \ A).card := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm] at h2
    omega
  have : (A \ B).card = 0 ∨ (A \ B).card = 1 ∨ 1 < (A \ B).card := by omega
  rcases this with h0 | h1 | h2
  · have h0' : (B \ A).card = 0 := by omega
    simp [h0, h0']
  · have h1' : (B \ A).card = 1 := by omega
    simp [h1, h1']
  · have n0 : ¬ (A \ B).card = 0 := by omega
    have n1 : ¬ (A \ B).card = 1 := by omega
    simp [corr_zero h2, n0, n1]

theorem gram {k : ℕ} (hk : k+1 < n) :
    dot (chi (n:=n) (k+1)) (chi (k+1)) = 2 * fact n := by
  rw [chi_dot, gram_split, slice_mass (by norm_num) (by norm_num) (diag_exists hk),
    slice_mass (by norm_num) (by norm_num) (adj_exists hk)]
  ring

theorem gram_prev {k : ℕ} (hk : k+1 < n) :
    dot (chi (n:=n) (k+1)) (chi k) = fact n := by
  have h : Total (sets n (k+1) ×ˢ sets n k) = Total (slice n (k+1) k 1 0) := by
    unfold Total slice
    rw [sum_filter]
    apply sum_congr rfl
    rintro ⟨A, B⟩ hp
    simp only [mem_product, mem_sets] at hp
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm] at h2
    show corr A B = if (A \ B).card = 1 ∧ (B \ A).card = 0 then corr A B else 0
    split_ifs with hc
    · rfl
    · apply corr_zero
      omega
  rw [chi_dot, h, slice_mass (by norm_num) (by norm_num) (nested_exists hk)]

theorem gram_far {i j : ℕ} (h : j+1 < i) :
    dot (chi (n:=n) i) (chi j) = 0 := by
  rw [chi_dot]
  unfold Total
  apply sum_eq_zero
  rintro ⟨A, B⟩ hp
  simp only [mem_product, mem_sets] at hp
  have h1 := card_sdiff_add_card_inter A B
  have h3 : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
  apply corr_zero
  dsimp only; omega

end Long
