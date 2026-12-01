import LeanProofs.Pawns186096.Dispatch

/-!
# MathOverflow 186096 (removing pawns), three rows: `F3 + D_{2j}` is a P-position

Rules, `Move`, `IsP` (well-founded recursion on the pawn count) and the kernel criterion are in
`Pawns186096/Game.lean`; the bridge from positions to column-type counts is in
`Pawns186096/State.lean` (both hand-written). The candidate P-set `Q` (`QDefs.lean`), its
independence and absorption on every core with at most three A-columns (`Cores/*.lean`) and the
target inclusion (`Dispatch.lean`) are generated from the certificate `candidate.json` by
`lean-gen/gen_lean.py`; every case there is closed by `omega` (or `decide` on a literal).

Headline results:
* `isP_iff_Q`: on positions with at most three A-columns, P-positions are exactly `Q`.
* `F3D_even_isP`: three full columns plus `2j` columns `{B, C}` form a P-position, for every `j`.
* `board3_isP`: the full `3 × 3` board is a P-position.
* `board_odd_N`: for odd `n ≥ 5` the full `3 × n` board is an N-position (first player wins), by
  removing row A's pawns from `n - 3` columns (`board_move`).
-/

namespace Pawns186096

/-- On the move-closed family `U` (at most three columns hold a row-A pawn), `IsP` is `Q`. -/
theorem isP_iff_Q (s : Pos) (hs : U s) : IsP s ↔ Qabs (st s) :=
  isP_iff_of_kernel U (fun s => Qabs (st s)) (fun _ _ hs h => U_of_move hs h)
    (fun s t hs hq h hqt => indep_all (st s) (st t) hs hq (smove_of_move h) hqt)
    (fun s hs hq => by
      rcases absorb_all (st s) hs with h | ⟨τ, hτ, hq'⟩
      · exact absurd h hq
      · obtain ⟨t, ht, rfl⟩ := exists_move_of_smove s hτ
        exact ⟨t, ht, hq'⟩) s hs

/-- A full column `{A, B, C}`. -/
abbrev full : Col := {0, 1, 2}

/-- `F3 + D_d`: three full columns and `d` columns `{B, C}`. -/
def F3D (d : ℕ) : Pos := Multiset.replicate 3 full + Multiset.replicate d {1, 2}

/-- The full `3 × n` board. -/
def board (n : ℕ) : Pos := Multiset.replicate n full

lemma st_F3D (d : ℕ) : st (F3D d) = ⟨0, 0, 0, 0, 0, d, 3⟩ := by
  simp (config := {decide := true}) [st, F3D, Multiset.count_replicate]

/-- **Target T.** `F3 + D_{2j}` is a P-position for every `j`. -/
theorem F3D_even_isP (j : ℕ) : IsP (F3D (2 * j)) := by
  have hU : U (F3D (2 * j)) := by simp [U, st_F3D, St.acols]
  rw [isP_iff_Q _ hU, st_F3D]
  exact target_Q j

/-- The `3 × 3` board is `F3 + D_0`, a P-position. -/
theorem board3_isP : IsP (board 3) := by
  have : board 3 = F3D (2 * 0) := by simp [board, F3D]
  rw [this]
  exact F3D_even_isP 0

/-- Removing row A's pawns from `n - 3` full columns turns the `3 × n` board into `F3 + D_{n-3}`. -/
theorem board_move (n : ℕ) (hn : 4 ≤ n) : Move (board n) (F3D (n - 3)) := by
  have hT : Multiset.replicate (n - 3) full ≤ board n :=
    (Multiset.replicate_le_replicate full).mpr (by omega)
  have hne : Multiset.replicate (n - 3) full ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; simp at this; omega
  have hr : ∀ x ∈ Multiset.replicate (n - 3) full, (0 : Fin 3) ∈ x := by
    intro x hx
    rw [Multiset.eq_of_mem_replicate hx]
    decide
  have h := Move.row (board n) _ 0 hT hne hr
  convert h using 1
  have hsplit : board n = Multiset.replicate 3 full + Multiset.replicate (n - 3) full := by
    rw [board, ← Multiset.replicate_add]; congr 1; omega
  rw [hsplit, add_tsub_cancel_right, Multiset.map_replicate, F3D]
  congr 2

/-- **Corollary.** For odd `n ≥ 5` the full `3 × n` board is an N-position: the first player wins. -/
theorem board_odd_N (n : ℕ) (hn : 5 ≤ n) (hodd : n % 2 = 1) : ¬ IsP (board n) := by
  rw [isP_iff]
  push_neg
  refine ⟨F3D (n - 3), board_move n (by omega), ?_⟩
  have : n - 3 = 2 * ((n - 3) / 2) := by omega
  rw [this]
  exact F3D_even_isP _

end Pawns186096

#print axioms Pawns186096.isP_iff
#print axioms Pawns186096.isP_iff_Q
#print axioms Pawns186096.F3D_even_isP
#print axioms Pawns186096.board3_isP
#print axioms Pawns186096.board_odd_N
