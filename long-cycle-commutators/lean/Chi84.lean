import Orbit84
import Tr84
import Row84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem chi_cg (k : ℕ) (u g : G n) : chi k (cg u g) = chi k g := by
  unfold chi
  symm
  refine Finset.sum_nbij' (act u) (act u⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_sets] at hA ⊢
    rw [act_card]; exact hA
  · intro A hA
    rw [mem_sets] at hA ⊢
    rw [act_card]; exact hA
  · intro A _
    rw [← act_mul, inv_mul_cancel, act_one]
  · intro A _
    rw [← act_mul, mul_inv_cancel, act_one]
  · intro A _
    exact (val_cg A u g).symm

theorem chi_inv (k : ℕ) (g : G n) : chi k g⁻¹ = chi k g := by
  unfold chi
  simp only [val_inv]

theorem chi_one (k : ℕ) : chi k (1 : G n) = n.choose k := by
  simp [chi, card_sets]

theorem chi_zero (g : G n) : chi 0 g = 1 := by
  have h : sets n 0 = {∅} := by
    ext A; simp [mem_sets]
  unfold chi
  rw [h, sum_singleton]
  exact (val_eq (A := (∅ : Sub n)) (g := g) (h := 1) (by simp)).trans (val_one _)

theorem chi_dot (i j : ℕ) : dot (chi (n:=n) i) (chi j) = Total ((sets n i) ×ˢ (sets n j)) := by
  unfold dot Total
  rw [sum_product]
  simp only [corr, chi, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  exact sum_comm

theorem row_sum (k : ℕ) (g h : G n) : ker k g h = ∑ A ∈ sets n k, Row A g h := by
  unfold ker chi Row
  exact sum_comm

theorem row_id {k : ℕ} {A : Sub n} (hA : A ∈ sets n k) (h : G n) :
    Row A 1 h = fact n / (n.choose k : ℚ) * chi k h := by
  have hc : (n.choose k : ℚ) ≠ 0 := by
    have h3 := card_sets n k
    have h2 : 0 < (sets n k).card := card_pos.mpr ⟨A, hA⟩
    rw [h3] at h2
    exact_mod_cast h2.ne'
  have h1 : ker k 1 h = fact n * chi k h := by
    unfold ker
    simp only [one_mul, chi_cg, sum_const, card_univ, nsmul_eq_mul, gcard]
  have h2 : ker k 1 h = (n.choose k : ℚ) * Row A 1 h := by
    rw [row_sum]
    have key : ∀ B ∈ sets n k, Row B 1 h = Row A 1 h := by
      intro B hB
      have hA' := mem_sets.mp hA
      have hB' := mem_sets.mp hB
      obtain ⟨u, hu⟩ := trans_sub (A := A) (B := B) (hA'.trans hB'.symm)
      have e : Row B 1 h = Row (act u A) (cg u 1) h := by
        rw [hu]; simp [cg]
      rw [e, row_cg]
    rw [sum_congr rfl key, sum_const, card_sets, nsmul_eq_mul]
  rw [h1] at h2
  rw [div_mul_eq_mul_div, eq_div_iff hc]
  linarith

end Long
