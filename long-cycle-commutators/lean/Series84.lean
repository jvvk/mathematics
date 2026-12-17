import Orbit84
import Norm84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem hook_series (n : ℕ) (hn : Odd n) :
  ((n:ℚ)+1) * (∑ k ∈ range n, (-1:ℚ)^k * (fact n / dim n k)) =
    2 * n * fact n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by obtain ⟨j, hj⟩ := hn; omega⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, ∀ k, f k =
      (-1:ℚ)^k * (k.factorial:ℚ) * ((m+1-k).factorial:ℚ) := ⟨_, fun _ => rfl⟩
  have key : ∀ k ∈ range (m+1),
      (((m+1:ℕ):ℚ)+1) * ((-1:ℚ)^k * (fact (m+1) / dim (m+1) k))
        = ((m+1:ℕ):ℚ) * (f k - f (k+1)) := by
    intro k hk
    have hk' := mem_range.mp hk
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ m by omega)
    have hq : (m.choose k:ℚ) * (k.factorial:ℚ) * ((m-k).factorial:ℚ)
        = (m.factorial:ℚ) := by exact_mod_cast h
    have hpos := dim_pos (n:=m+1) hk'
    have hd : dim (m+1) k = (m.choose k:ℚ) := by simp [dim]
    rw [hd] at hpos
    have hF : fact (m+1) = ((m:ℚ)+1) * (m.factorial:ℚ) := by
      simp [fact, Nat.factorial_succ]
    have e : fact (m+1) / dim (m+1) k
        = ((m:ℚ)+1) * ((k.factorial:ℚ) * ((m-k).factorial:ℚ)) := by
      rw [hd, div_eq_iff hpos.ne', hF, ← hq]; ring
    have e1 : m+1-k = (m-k)+1 := by omega
    have e2 : m+1-(k+1) = m-k := by omega
    rw [hf, hf, e1, e2, e]
    simp only [Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub (show k ≤ m by omega)]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl key, ← Finset.mul_sum,
    Finset.sum_range_sub', hf, hf]
  have ho : (-1:ℚ)^(m+1) = -1 := hn.neg_one_pow
  rw [ho]
  simp [fact]
  ring

end Long
