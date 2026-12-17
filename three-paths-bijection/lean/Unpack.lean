import PathDefs
import Blocks
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem opp_mid {m n : ℕ} {w : Rows} (hw : Opp m n w) : w.2 (m+n+1) = 0 := by
  obtain ⟨⟨⟨h0a,h0b,hba,hbb,h2,hlo,hhi⟩,hta,htb,hsa,hsb⟩,h1⟩ := hw
  have hh : ∀ k, m+n+1 < k → k ≤ 2*(m+n+1) → 2 ≤ ht (m+n+1) w k := hhi
  have h1' : ht (m+n+1) w (m+n+1) = 1 := h1
  have s := second_ht (d:=m+n) (k:=0) w (Nat.zero_le _)
  simp only [Finset.sum_range_zero, Nat.add_zero] at s
  have := hh (m+n+2) (by omega) (by omega)
  have hb := hbb (m+n+1)
  omega

theorem opp_paths {m n : ℕ} {w : Rows} (hw : Opp m n w) : Paths m n (unpack (m+n) w) := by
  have hb0 := opp_mid hw
  obtain ⟨⟨⟨h0a,h0b,hba,hbb,h2,hlo,hhi⟩,hta,htb,hsa,hsb⟩,h1⟩ := hw
  have hl : ∀ k, 1 ≤ k → k ≤ m+n+1 → 1 ≤ ht (m+n+1) w k := hlo
  have hh : ∀ k, m+n+1 < k → k ≤ 2*(m+n+1) → 2 ≤ ht (m+n+1) w k := hhi
  have h1' : ht (m+n+1) w (m+n+1) = 1 := h1
  have h2' : ht (m+n+1) w (2*(m+n+1)) = 2 := h2
  have F : ∀ k ≤ m+n, ht (m+n+1) w (1+k) = w.1 0 - w.2 0
      + (∑ i ∈ range k, block (m+n) 1 w.1 i) - ∑ i ∈ range k, block (m+n) 1 w.2 i :=
    fun k hk => first_ht w hk
  have S : ∀ k ≤ m+n, ht (m+n+1) w (m+n+2+k) = ht (m+n+1) w (m+n+1)
      + (w.1 0 - w.2 (m+n+1)) + (∑ i ∈ range k, block (m+n) 1 w.1 i)
      - ∑ i ∈ range k, block (m+n) (m+n+2) w.2 i :=
    fun k hk => second_ht w hk
  have e : 1 + (m+n) = m+n+1 := by omega
  have e2 : m+n+2+(m+n) = 2*(m+n+1) := by omega
  have hA0 := block_sum (d:=m+n) (start:=1) (k:=m+n) w.1 le_rfl
  rw [e] at hA0
  simp only [Finset.sum_range_one] at hA0
  have hA : (∑ i ∈ range (m+n), block (m+n) 1 w.1 i) = n := by omega
  have f := F (m+n) le_rfl
  rw [e] at f
  have hB : (∑ i ∈ range (m+n), block (m+n) 1 w.2 i) = n := by omega
  have s2 := S (m+n) le_rfl
  rw [e2] at s2
  have hC : (∑ i ∈ range (m+n), block (m+n) (m+n+2) w.2 i) = n := by omega
  refine ⟨⟨block_bits hba, fun i hi => block_zero _ _ _ i hi, hA⟩,
    ⟨block_bits hbb, fun i hi => block_zero _ _ _ i hi, hB⟩,
    ⟨block_bits hbb, fun i hi => block_zero _ _ _ i hi, hC⟩, ?_, ?_⟩
  · intro k hk
    show (∑ i ∈ range k, block (m+n) 1 w.2 i) ≤ ∑ i ∈ range k, block (m+n) 1 w.1 i
    have f := F k hk
    have := hl (1+k) (by omega) (by omega)
    omega
  · intro k hk
    show (∑ i ∈ range k, block (m+n) (m+n+2) w.2 i) ≤ ∑ i ∈ range k, block (m+n) 1 w.1 i
    have f := S k hk
    have := hh (m+n+2+k) (by omega) (by omega)
    omega

theorem pack_unpack {m n : ℕ} {w : Rows} (hw : Opp m n w) : pack (m+n) (unpack (m+n) w) = w := by
  have hb0 := opp_mid hw
  obtain ⟨⟨⟨h0a,h0b,hba,hbb,h2,hlo,hhi⟩,hta,htb,hsa,hsb⟩,h1⟩ := hw
  apply Prod.ext
  · funext i
    simp only [pack, unpack]
    by_cases h0 : i = 0
    · subst h0
      simp [h0a]
    · rw [ite_eq_right h0]
      simp only [block]
      by_cases h3 : i - 1 < m+n
      · rw [ite_eq_left h3]
        rw [show 1 + (i-1) = i by omega]
      · rw [ite_eq_right h3]
        exact (hta i (by omega)).symm
  · funext i
    simp only [pack, unpack]
    by_cases h0 : i = 0
    · subst h0
      simp [h0b]
    · rw [ite_eq_right h0]
      by_cases h1 : i ≤ m+n
      · rw [ite_eq_left h1]
        simp only [block]
        have h3 : i - 1 < m+n := by omega
        rw [ite_eq_left h3]
        rw [show 1 + (i-1) = i by omega]
      · rw [ite_eq_right h1]
        by_cases h2 : i = m+n+1
        · rw [ite_eq_left h2, h2]
          exact hb0.symm
        · rw [ite_eq_right h2]
          simp only [block]
          by_cases h3 : i - (m+n+2) < m+n
          · rw [ite_eq_left h3]
            rw [show m+n+2+(i-(m+n+2)) = i by omega]
          · rw [ite_eq_right h3]
            exact (htb i (by omega)).symm

end KN
