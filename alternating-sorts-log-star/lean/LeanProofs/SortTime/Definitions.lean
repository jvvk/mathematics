import Mathlib

/-!
# MO 513971: mean convergence time of alternating lexicographic row and column sorting

Statement contract (definitions and the main theorem). The proof follows the Codex route
(`mo-513971/route-r1/proof.md`, 29 Dec 2026); proofs formalised by Codex, 29 Dec 2026.

* A matrix is `Fin m → Fin N → Bool` (row index first). Rows and columns are compared
  lexicographically, entries ordered `false < true`, the column (resp. row) index read in
  increasing order.
* `rowSort A` reorders the rows into increasing lexicographic order, `colSort A` the columns.
  The result is a matrix, so ties between equal rows do not matter.
* `seq A t`: `A(0) = A`, then row sort, column sort, row sort, ...
* `T A = min {t ≥ 1 : rowSort (seq A t) = seq A t ∧ colSort (seq A t) = seq A t}`.
* `logStar n`: iterated base-2 logarithm, `0` for `n ≤ 1`, else `1 + logStar ⌊log₂ n⌋`.
* Main theorem: the average of `|T A - 2 logStar n|` over all `2^(n²)` square matrices is
  bounded independently of `n`; hence `μ n = 2 log* n + O(1)`.
-/

namespace SortTime

open Finset

/-- Boolean matrices with `m` rows and `N` columns. -/
abbrev Mat (m N : ℕ) := Fin m → Fin N → Bool

/-- The transpose. -/
def tr {m N : ℕ} (A : Mat m N) : Mat N m := fun j i => A i j

/-- Rows into increasing lexicographic order. -/
noncomputable def rowSort {m N : ℕ} (A : Mat m N) : Mat m N :=
  A ∘ Tuple.sort (fun i => toLex (A i))

/-- Columns into increasing lexicographic order (each column read top to bottom). -/
noncomputable def colSort {m N : ℕ} (A : Mat m N) : Mat m N :=
  tr (rowSort (tr A))

/-- The alternating process, starting with a row sort. -/
noncomputable def seq {m N : ℕ} (A : Mat m N) : ℕ → Mat m N
  | 0 => A
  | t + 1 => if t % 2 = 0 then rowSort (seq A t) else colSort (seq A t)

/-- Both sorts fix the matrix. -/
def Fixed {m N : ℕ} (B : Mat m N) : Prop := rowSort B = B ∧ colSort B = B

/-- The convergence time `T(A)` (`sInf ∅ = 0`; the set is nonempty, see the proofs). -/
noncomputable def T {m N : ℕ} (A : Mat m N) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ Fixed (seq A t)}

/-- Iterated base-2 logarithm with stopping threshold 1. -/
def logStar : ℕ → ℕ
  | n => if h : n ≤ 1 then 0 else 1 + logStar (Nat.log 2 n)
decreasing_by exact Nat.log_lt_self 2 (by omega)

/-- The mean `μ_n = E[T(A_n)]` for a uniform random `n × n` binary matrix. -/
noncomputable def mu (n : ℕ) : ℝ :=
  (∑ A : Mat n n, (T A : ℝ)) / 2 ^ (n * n)

end SortTime
