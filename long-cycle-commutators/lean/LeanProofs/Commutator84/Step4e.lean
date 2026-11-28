import LeanProofs.Commutator84.Step4d

/-!
# Section 4: Steps 1 to 4 together

`O_eq`: for `n ≥ 1`, `O_n = 4 ∑_{A, B} w_A(|B|) ∑_{z ∈ A ∩ B} T(U - z)`, where `w_A(b) = (|A| - 1)! (b - 1)!` when
`|A| + b = n + 1` and `0` otherwise: after the four steps, what is left is four copies of the tuples with an extra
point `z` carrying both marks, and the two words on the other points.
-/

namespace Commutator84.Step4

open Finset Commutator84

variable {n : ℕ}

/-- The weight of `(A, B)`: the auxiliary permutations, when `|A| + |B| = n + 1`. -/
def wA (A : Finset (Fin n)) (b : ℕ) : ℤ := if A.card + b = n + 1 then ((A.card - 1).factorial * (b - 1).factorial : ℕ) else 0

/-- The four cases of Step 4 for fixed `A`, `B`. -/
def H (A B : Finset (Fin n)) : ℤ :=
  T (fR A B) univ - ∑ p, ms (decide (p ∈ B)) * T (fR A B) (univ.erase p)
    - ∑ q, ms (decide (q ∈ A)) * T (fR A B) (univ.erase q)
    + ∑ p, ∑ q ∈ univ.erase p, ms (decide (p ∈ B)) * ms (decide (q ∈ A)) * T (fR A B) ((univ.erase p).erase q)

lemma colS_eq (A B : Finset (Fin n)) (κ : Col n) : colS (A, B, κ) = SS κ := by
  ext y; simp [colS, SS, col, Prod.ext_iff]

lemma colR_eq (A B : Finset (Fin n)) (κ : Col n) : colR (A, B, κ) = RS κ := by
  ext y; simp [colR, RS, col, Prod.ext_iff]

/-- The sum left by Step 3, grouped by `(A, B)`. -/
lemma step3_sum_AB (n : ℕ) :
    ∑ c ∈ univ.filter (fun c : Dat n => Small c),
        ((colS c).card.factorial * (colR c).card.factorial : ℕ) *
          ((-1) ^ ((colP (tup 1 c)).card + (colQ (tup 1 c)).card) * (∏ y, pf (tup 1 c) y) * wtE (tup 1 c)) =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), wA A B.card * H A B := by
  rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [H, ← colour_sum_eq n A B, ← sum_colourings n A B, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [Small, wA, Fk]
  rw [colS_eq, colR_eq]
  have hP : colP (tup 1 (A, B, κ)) = PS κ := rfl
  have hQ : colQ (tup 1 (A, B, κ)) = QS κ := rfl
  have hpf : ∀ y, pf (tup 1 (A, B, κ)) y = pfk A B κ y := fun y => rfl
  have hwt : wtE (tup 1 (A, B, κ)) = (((A.card - 1).factorial * (B.card - 1).factorial : ℕ) : ℤ) := rfl
  simp only [hP, hQ, hpf, hwt]
  split_ifs <;> first | (exfalso; tauto) | rfl | ring

/-- The exchange, inside the sum over `(A, B)`. -/
lemma sum_H_exchange (n : ℕ) :
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), wA A B.card * H A B =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), wA A B.card *
        (T (fR A B) univ - ∑ p, ms (decide (p ∈ B)) * T (fR A B) (univ.erase p)
          - ∑ q, ms (decide (q ∈ A)) * T (fR A B) (univ.erase q)
          + ∑ p, ∑ q ∈ univ.erase p, fR A B q * T (fR A B) ((univ.erase p).erase q)) := by
  have hY : ∀ A : Finset (Fin n), ∑ B : Finset (Fin n), wA A B.card *
      (∑ p, ∑ q ∈ univ.erase p, ms (decide (p ∈ B)) * ms (decide (q ∈ A)) * T (fR A B) ((univ.erase p).erase q)) =
      ∑ B : Finset (Fin n), wA A B.card * (∑ p, ∑ q ∈ univ.erase p, fR A B q * T (fR A B) ((univ.erase p).erase q)) := by
    intro A
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact exchange A p q (wA A)
  simp only [H, mul_add, Finset.sum_add_distrib, hY]

/-- **Steps 1 to 4.** -/
theorem O_eq (hn : 0 < n) :
    O n = 4 * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), wA A B.card * ∑ z ∈ A ∩ B, T (fR A B) (univ.erase z) := by
  rw [← E_eq_O, E_eq_step3, step3_sum_eq, step3_sum_AB, sum_H_exchange]
  simp only [cancel hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun z _ => ?_
  ring

end Commutator84.Step4
