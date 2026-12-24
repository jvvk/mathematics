import SawBound.Packed
namespace SawBound.Pack
open Finset

theorem slot_tail (x i : ℕ) : slot (x/radix) i = slot x (i+1) := by
  rw [slot_eq,slot_eq,Nat.div_div_eq_div_mul,pow_succ']

theorem slot_shift (x i : ℕ) : slot (radix*x) (i+1) = slot x i := by
  rw [← slot_tail,Nat.mul_div_cancel_left _ (by decide : 0 < radix)]

theorem slot_head (x : ℕ) : slot x 0 = x%radix := by simp [slot_eq]

theorem conv {n x y : ℕ} (hn : n < 2304) (hx : ∀ k ≤ n, slot x k < cap64)
    (hy : ∀ k ≤ n, slot y k < cap64) :
    slot (x*y) n = ∑ k ∈ range (n+1), slot x k * slot y (n-k) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    let t := x/radix*y
    have tail (i : ℕ) (hi : i < n) : slot t i =
        ∑ k ∈ range (i+1), slot x (k+1) * slot y (i-k) := by
      simp only [t,ih i hi (by omega) (x := x/radix)
        (fun k hk => by rw [slot_tail]; exact hx _ (by omega))
        (fun k hk => hy _ (by omega)),slot_tail]
    have head (i : ℕ) (hi : i ≤ n) :
        slot (slot x 0 * y) i = slot x 0 * slot y i := by
      apply mul_slot
      intro k hk
      exact lt_of_le_of_lt (Nat.mul_le_mul (hx 0 (by omega)).le (hy k (by omega)).le)
        (by decide : cap64*cap64 < radix)
    have sumok (i : ℕ) (hi : i ≤ n) :
        slot (slot x 0*y) i + slot (radix*t) i < radix := by
      rw [head i hi]
      have h : slot (radix*t) i ≤ 2304*(cap64*cap64) := by
        cases i with
        | zero => simp [slot_head]
        | succ i =>
          rw [slot_shift,tail i (by omega)]
          calc
            _ ≤ ∑ _k ∈ range (i+1), cap64*cap64 := by
              refine sum_le_sum fun k hk => ?_
              have := mem_range.mp hk
              exact Nat.mul_le_mul (hx _ (by omega)).le (hy _ (by omega)).le
            _ = (i+1)*(cap64*cap64) := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul (hx 0 (by omega)).le (hy i hi).le) h)
        (by decide : cap64*cap64 + 2304*(cap64*cap64) < radix)
    have e : x*y = slot x 0*y + radix*t := by
      rw [slot_head,show radix*t = radix*(x/radix)*y from (mul_assoc _ _ _).symm,
        ← add_mul,Nat.mod_add_div]
    rw [e,add_slot sumok,head n le_rfl,sum_range_succ',Nat.sub_zero,add_comm]
    cases n with
    | zero => simp [slot_head]
    | succ n => rw [slot_shift,tail n (by omega)]; simp

def inner (a b : ℕ) := 2 * slot (a*b) 2303
def Reversed (b c : ℕ) := ∀ g : Gap, slot b (2303-idx g) = entry c g.swap

set_option maxRecDepth 8192
theorem inner_eq {a b c : ℕ} (ha : Small a) (hb : Small b) (hr : Reversed b c) :
    inner a b = 2 * ∑ g : Gap, entry a g * entry c g.swap := by
  rw [inner,conv (by decide : 2303 < 2304) (fun k hk => ha k (by omega))
      (fun k hk => hb k (by omega)),← Fin.sum_univ_eq_sum_range]
  apply congrArg (fun n : ℕ => 2*n)
  symm
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun g => ?_
  rw [← hr]
  rfl
end SawBound.Pack
