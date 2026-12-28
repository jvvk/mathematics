/-
# No word over three letters is 1082-delicate square-free

The finite estimates `Est` hold, so the conditional theorems of `SquareFreeFinal` hold outright.
-/
import LeanProofs.Delicate.SquareFreeFinal
import LeanProofs.Delicate.BridgeCount
import LeanProofs.Delicate.SquareSum
import LeanProofs.Delicate.Scores

namespace Delicate.Ternary

open Finset DelicateCompute

/-- The finite estimates. -/
noncomputable def est : Est where
  h := hh
  q := score
  alt := alt
  h_nonneg := hh_nonneg
  h_le_one := hh_le_one
  h_low _ := hh_low
  step _ := hh_step
  live _ _ h hw hv := hh_live h hw (by omega)
  local47 _ _ _ := hh_local
  bridge_low _ _ hw hz := (hundred hw hz).1
  bridge_high w z j hw hz hj := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact bridge_high z hz n w hw
  sq_live _ := hh_square
  sq_sum := hh_sq_sum
  score w c h := by
    classical
    obtain ⟨h1, h2, h3⟩ := score_spec w c h
    refine ⟨h1, h2, fun j hj => (h3 j hj).trans (le_of_eq ?_)⟩
    rw [tot, paths, filter_filter, sum_filter]
  walk := score_walk

/-- **Every nonempty square-free word over three letters has a different square-free word of the same
length at Hamming distance at most 1082.** -/
theorem exists_squareFree_near {n : ℕ} (hn : 0 < n) (w : Fin n → Fin 3)
    (hw : SquareFree (List.ofFn w)) :
    ∃ v : Fin n → Fin 3, v ≠ w ∧ SquareFree (List.ofFn v) ∧ hammingDist v w ≤ 1082 :=
  exists_hammingDist_le est hn w hw

/-- **No word over three letters is 1082-delicate square-free.** -/
theorem not_isDelicate_squareFree {n : ℕ} (w : Fin n → Fin 3) : ¬ IsDelicate 1082 w :=
  not_isDelicate est w

end Delicate.Ternary
