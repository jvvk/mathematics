import Orbit84
import Gram84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem dot_symm (f h : G n → ℚ) : dot f h = dot h f := by
  unfold dot
  exact Finset.sum_congr rfl fun g _ => mul_comm _ _

theorem dot_sub_left' (a b h : G n → ℚ) :
    dot (fun g => a g - b g) h = dot a h - dot b h := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_sub_right' (f a b : G n → ℚ) :
    dot f (fun g => a g - b g) = dot f a - dot f b := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

theorem hook_far {i j : ℕ} (h : j+1 < i) : dot (chi (n:=n) i) (hook n j) = 0 := by
  induction j generalizing i with
  | zero =>
    show dot (chi (n:=n) i) (chi 0) = 0
    exact gram_far h
  | succ j ih =>
    show dot (chi (n:=n) i) (fun g => chi (j+1) g - hook n j g) = 0
    have h1 : dot (chi (n:=n) i) (chi (j+1)) = 0 := gram_far (i:=i) (j:=j+1) (by omega)
    have h2 : dot (chi (n:=n) i) (hook n j) = 0 := ih (i:=i) (by omega)
    rw [dot_sub_right', h1, h2]; simp

theorem hook_prev {k : ℕ} (hk : k+1 < n) : dot (chi (n:=n) (k+1)) (hook n k) = fact n := by
  cases k with
  | zero =>
    show dot (chi (n:=n) 1) (chi 0) = fact n
    exact gram_prev hk
  | succ k =>
    show dot (chi (n:=n) (k+1+1)) (fun g => chi (k+1) g - hook n k g) = fact n
    have h1 : dot (chi (n:=n) (k+1+1)) (chi (k+1)) = fact n := gram_prev (k:=k+1) hk
    have h2 : dot (chi (n:=n) (k+1+1)) (hook n k) = 0 := hook_far (i:=k+1+1) (j:=k) (by omega)
    rw [dot_sub_right', h1, h2]; simp

theorem hook_norm {k : ℕ} (hk : k < n) : dot (hook n k) (hook n k) = fact n := by
  induction k with
  | zero =>
    show dot (chi (n:=n) 0) (chi 0) = fact n
    simp [dot, chi_zero, fact, Fintype.card_perm]
  | succ k ih =>
    show dot (fun g => chi (k+1) g - hook n k g) (fun g => chi (k+1) g - hook n k g) = fact n
    have e1 := gram (n:=n) hk
    have e2 := hook_prev (n:=n) hk
    have e3 := ih (by omega)
    rw [dot_sub_left', dot_sub_right', dot_sub_right', dot_symm (hook n k) (chi (k+1)),
      e1, e2, e3]
    ring

theorem hook_orth {i j : ℕ} (hi : i < n) (hj : j < i) : dot (hook n i) (hook n j) = 0 := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    show dot (fun g => chi (i+1) g - hook n i g) (hook n j) = 0
    rw [dot_sub_left']
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [hook_far (i:=i+1) (j:=j) (by omega), ih (j:=j) (by omega) h]; simp
    · subst h
      rw [hook_prev hi, hook_norm (by omega)]; simp

theorem hook_one {k : ℕ} (hk : k < n) : hook n k 1 = dim n k := by
  induction k with
  | zero => simp [hook, dim, chi_zero]
  | succ k ih =>
    show chi (k+1) 1 - hook n k 1 = dim n (k+1)
    rw [chi_one, ih (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    have this : ((m+1).choose (k+1) : ℚ) = m.choose k + m.choose (k+1) := by
      exact_mod_cast Nat.choose_succ_succ m k
    simp only [dim, Nat.add_sub_cancel]
    rw [this]; ring

theorem hook_inv (k : ℕ) (g : G n) : hook n k g⁻¹ = hook n k g := by
  induction k with
  | zero => exact chi_inv 0 g
  | succ k ih =>
    show chi (k+1) g⁻¹ - hook n k g⁻¹ = chi (k+1) g - hook n k g
    rw [chi_inv, ih]

theorem hook_cg (k : ℕ) (u g : G n) : hook n k (cg u g) = hook n k g := by
  induction k with
  | zero => exact chi_cg 0 u g
  | succ k ih =>
    show chi (k+1) (cg u g) - hook n k (cg u g) = chi (k+1) g - hook n k g
    rw [chi_cg, ih]

theorem dim_pos {k : ℕ} (hk : k < n) : 0 < dim n k := by
  unfold dim
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

end Long
