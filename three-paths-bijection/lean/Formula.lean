import PathDefs
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem product_formula (m n f : ℕ)
    (h : (len m n).choose n * (2*len m n).choose (2*n+1) =
         (len m n).choose (n+1) * (2*len m n).choose (2*n) + len m n * f) :
    f = (m+n+1).factorial * (2*m+2*n+1).factorial /
      ((m+1).factorial * (2*m+1).factorial * (n+1).factorial * (2*n+1).factorial) := by
  have h' : (m+n+1).choose n * (2*(m+n+1)).choose (2*n+1) =
      (m+n+1).choose (n+1) * (2*(m+n+1)).choose (2*n) + (m+n+1) * f := h
  have k1 := Nat.choose_succ_right_eq (m+n+1) n
  have k2 := Nat.choose_succ_right_eq (2*(m+n+1)) (2*n)
  have e5 : m+n+1-n = m+1 := by omega
  have e6 : 2*(m+n+1)-2*n = 2*(m+1) := by omega
  rw [e5] at k1
  rw [e6] at k2
  have hA : 2*(n+1)*((m+n+1).choose (n+1) * (2*(m+n+1)).choose (2*n)) =
      (2*n+1)*((m+n+1).choose n * (2*(m+n+1)).choose (2*n+1)) := by
    calc 2*(n+1)*((m+n+1).choose (n+1) * (2*(m+n+1)).choose (2*n))
        = 2*((m+n+1).choose (n+1) * (n+1)) * (2*(m+n+1)).choose (2*n) := by ring
      _ = 2*((m+n+1).choose n * (m+1)) * (2*(m+n+1)).choose (2*n) := by rw [k1]
      _ = (m+n+1).choose n * ((2*(m+n+1)).choose (2*n) * (2*(m+1))) := by ring
      _ = (m+n+1).choose n * ((2*(m+n+1)).choose (2*n+1) * (2*n+1)) := by rw [k2]
      _ = (2*n+1)*((m+n+1).choose n * (2*(m+n+1)).choose (2*n+1)) := by ring
  have h3 : 2*(n+1)*((m+n+1).choose n * (2*(m+n+1)).choose (2*n+1)) =
      (2*n+1)*((m+n+1).choose n * (2*(m+n+1)).choose (2*n+1)) + 2*(n+1)*((m+n+1)*f) := by
    calc 2*(n+1)*((m+n+1).choose n * (2*(m+n+1)).choose (2*n+1))
        = 2*(n+1)*((m+n+1).choose (n+1) * (2*(m+n+1)).choose (2*n) + (m+n+1) * f) :=
          congrArg (fun z => 2*(n+1)*z) h'
      _ = 2*(n+1)*((m+n+1).choose (n+1) * (2*(m+n+1)).choose (2*n))
            + 2*(n+1)*((m+n+1)*f) := by ring
      _ = _ := by rw [hA]
  have h4 : 2*(n+1)*((m+n+1).choose n * (2*(m+n+1)).choose (2*n+1)) =
      (2*n+1)*((m+n+1).choose n * (2*(m+n+1)).choose (2*n+1)) +
        (m+n+1).choose n * (2*(m+n+1)).choose (2*n+1) := by ring
  have hf : (m+n+1).choose n * (2*(m+n+1)).choose (2*n+1) = 2*(n+1)*((m+n+1)*f) :=
    Nat.add_left_cancel (h4.symm.trans h3)
  have e1 : (m+n+1).choose n * n.factorial * (m+1).factorial = (m+n+1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n:=m+n+1) (k:=n) (by omega)
    rw [e5] at this; exact this
  have e2 : (2*(m+n+1)).choose (2*n+1) * (2*n+1).factorial * (2*m+1).factorial
      = (2*(m+n+1)).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n:=2*(m+n+1)) (k:=2*n+1) (by omega)
    have e : 2*(m+n+1)-(2*n+1) = 2*m+1 := by omega
    rw [e] at this; exact this
  have e3 : (2*(m+n+1)).factorial = (2*(m+n+1)) * (2*m+2*n+1).factorial := by
    have := Nat.factorial_succ (2*m+2*n+1)
    have e : 2*m+2*n+1+1 = 2*(m+n+1) := by ring
    rw [e] at this; exact this
  have e4 : (n+1).factorial = (n+1) * n.factorial := Nat.factorial_succ n
  have hmain : ((m+n+1).choose n * (2*(m+n+1)).choose (2*n+1)) *
      (n.factorial * (m+1).factorial * ((2*n+1).factorial * (2*m+1).factorial))
      = (m+n+1).factorial * (2*(m+n+1)).factorial := by
    calc _ = ((m+n+1).choose n * n.factorial * (m+1).factorial) *
          ((2*(m+n+1)).choose (2*n+1) * (2*n+1).factorial * (2*m+1).factorial) := by ring
      _ = _ := by rw [e1, e2]
  have key : 2*(m+n+1) * (((m+1).factorial * (2*m+1).factorial * (n+1).factorial
        * (2*n+1).factorial) * f)
      = 2*(m+n+1) * ((m+n+1).factorial * (2*m+2*n+1).factorial) := by
    calc 2*(m+n+1) * (((m+1).factorial * (2*m+1).factorial * (n+1).factorial
          * (2*n+1).factorial) * f)
        = 2*(n+1)*((m+n+1)*f) *
          (n.factorial * (m+1).factorial * ((2*n+1).factorial * (2*m+1).factorial)) := by
          rw [e4]; ring
      _ = ((m+n+1).choose n * (2*(m+n+1)).choose (2*n+1)) *
          (n.factorial * (m+1).factorial * ((2*n+1).factorial * (2*m+1).factorial)) := by
          rw [← hf]
      _ = (m+n+1).factorial * (2*(m+n+1)).factorial := hmain
      _ = 2*(m+n+1) * ((m+n+1).factorial * (2*m+2*n+1).factorial) := by
          rw [e3]; ring
  have key2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*(m+n+1)) key
  have hD : ((m+1).factorial * (2*m+1).factorial * (n+1).factorial * (2*n+1).factorial) ≠ 0 := by
    positivity
  exact Nat.eq_div_of_mul_eq_right hD (by rw [← key2])

end KN
