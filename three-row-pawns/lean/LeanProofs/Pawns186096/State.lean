import LeanProofs.Pawns186096.Game

/-!
# Column-type counts and the move relation on counts

A position is determined, for the game, by how many columns of each nonempty type it has.
`st s` records the seven counts (types `A, B, AB, C, AC, BC, ABC`, in bitmask order 1..7;
the field `d` counts `BC` columns). `SMove` lists every move as an explicit change of counts:
19 column moves, and the row moves `rowA`, `rowB`, `rowC` with the number of columns of each
type that lose their pawn in that row.

Bridge (both directions, all positions):
* `smove_of_move`: a move of the game induces an `SMove` on counts;
* `exists_move_of_smove`: every `SMove` from `st s` is realised by a move of the game from `s`.
-/

namespace Pawns186096

abbrev cA : Col := {0}
abbrev cB : Col := {1}
abbrev cAB : Col := {0, 1}
abbrev cC : Col := {2}
abbrev cAC : Col := {0, 2}
abbrev cD : Col := {1, 2}
abbrev cABC : Col := {0, 1, 2}

lemma col_cases (x : Col) :
    x = ∅ ∨ x = cA ∨ x = cB ∨ x = cAB ∨ x = cC ∨ x = cAC ∨ x = cD ∨ x = cABC := by
  revert x; decide

/-- Counts of the seven nonempty column types. `d` counts `BC` columns. -/
@[ext] structure St where
  a : ℕ
  b : ℕ
  ab : ℕ
  c : ℕ
  ac : ℕ
  d : ℕ
  abc : ℕ
  deriving DecidableEq

/-- The counts of a position. -/
def st (s : Pos) : St :=
  ⟨s.count cA, s.count cB, s.count cAB, s.count cC, s.count cAC, s.count cD, s.count cABC⟩

/-- Number of columns that still hold a pawn in row `A`. -/
def St.acols (σ : St) : ℕ := σ.a + σ.ab + σ.ac + σ.abc

/-- Moves on counts. Column moves are named by the column type and what is left of it. -/
inductive SMove (σ : St) : St → Prop
  | colA (h : 0 < σ.a) : SMove σ ⟨σ.a - 1, σ.b, σ.ab, σ.c, σ.ac, σ.d, σ.abc⟩
  | colB (h : 0 < σ.b) : SMove σ ⟨σ.a, σ.b - 1, σ.ab, σ.c, σ.ac, σ.d, σ.abc⟩
  | colC (h : 0 < σ.c) : SMove σ ⟨σ.a, σ.b, σ.ab, σ.c - 1, σ.ac, σ.d, σ.abc⟩
  | colD (h : 0 < σ.d) : SMove σ ⟨σ.a, σ.b, σ.ab, σ.c, σ.ac, σ.d - 1, σ.abc⟩
  | colDB (h : 0 < σ.d) : SMove σ ⟨σ.a, σ.b + 1, σ.ab, σ.c, σ.ac, σ.d - 1, σ.abc⟩
  | colDC (h : 0 < σ.d) : SMove σ ⟨σ.a, σ.b, σ.ab, σ.c + 1, σ.ac, σ.d - 1, σ.abc⟩
  | colAB (h : 0 < σ.ab) : SMove σ ⟨σ.a, σ.b, σ.ab - 1, σ.c, σ.ac, σ.d, σ.abc⟩
  | colABA (h : 0 < σ.ab) : SMove σ ⟨σ.a + 1, σ.b, σ.ab - 1, σ.c, σ.ac, σ.d, σ.abc⟩
  | colABB (h : 0 < σ.ab) : SMove σ ⟨σ.a, σ.b + 1, σ.ab - 1, σ.c, σ.ac, σ.d, σ.abc⟩
  | colAC (h : 0 < σ.ac) : SMove σ ⟨σ.a, σ.b, σ.ab, σ.c, σ.ac - 1, σ.d, σ.abc⟩
  | colACA (h : 0 < σ.ac) : SMove σ ⟨σ.a + 1, σ.b, σ.ab, σ.c, σ.ac - 1, σ.d, σ.abc⟩
  | colACC (h : 0 < σ.ac) : SMove σ ⟨σ.a, σ.b, σ.ab, σ.c + 1, σ.ac - 1, σ.d, σ.abc⟩
  | colABC (h : 0 < σ.abc) : SMove σ ⟨σ.a, σ.b, σ.ab, σ.c, σ.ac, σ.d, σ.abc - 1⟩
  | colABCA (h : 0 < σ.abc) : SMove σ ⟨σ.a + 1, σ.b, σ.ab, σ.c, σ.ac, σ.d, σ.abc - 1⟩
  | colABCB (h : 0 < σ.abc) : SMove σ ⟨σ.a, σ.b + 1, σ.ab, σ.c, σ.ac, σ.d, σ.abc - 1⟩
  | colABCC (h : 0 < σ.abc) : SMove σ ⟨σ.a, σ.b, σ.ab, σ.c + 1, σ.ac, σ.d, σ.abc - 1⟩
  | colABCAB (h : 0 < σ.abc) : SMove σ ⟨σ.a, σ.b, σ.ab + 1, σ.c, σ.ac, σ.d, σ.abc - 1⟩
  | colABCAC (h : 0 < σ.abc) : SMove σ ⟨σ.a, σ.b, σ.ab, σ.c, σ.ac + 1, σ.d, σ.abc - 1⟩
  | colABCD (h : 0 < σ.abc) : SMove σ ⟨σ.a, σ.b, σ.ab, σ.c, σ.ac, σ.d + 1, σ.abc - 1⟩
  /-- Row `A`: `m1, m3, m5, m7` columns of types `A, AB, AC, ABC` lose their `A` pawn. -/
  | rowA (m1 m3 m5 m7 : ℕ) (h1 : m1 ≤ σ.a) (h3 : m3 ≤ σ.ab) (h5 : m5 ≤ σ.ac) (h7 : m7 ≤ σ.abc)
      (hne : 0 < m1 + m3 + m5 + m7) :
      SMove σ ⟨σ.a - m1, σ.b + m3, σ.ab - m3, σ.c + m5, σ.ac - m5, σ.d + m7, σ.abc - m7⟩
  /-- Row `B`: `m2, m3, m6, m7` columns of types `B, AB, BC, ABC` lose their `B` pawn. -/
  | rowB (m2 m3 m6 m7 : ℕ) (h2 : m2 ≤ σ.b) (h3 : m3 ≤ σ.ab) (h6 : m6 ≤ σ.d) (h7 : m7 ≤ σ.abc)
      (hne : 0 < m2 + m3 + m6 + m7) :
      SMove σ ⟨σ.a + m3, σ.b - m2, σ.ab - m3, σ.c + m6, σ.ac + m7, σ.d - m6, σ.abc - m7⟩
  /-- Row `C`: `m4, m5, m6, m7` columns of types `C, AC, BC, ABC` lose their `C` pawn. -/
  | rowC (m4 m5 m6 m7 : ℕ) (h4 : m4 ≤ σ.c) (h5 : m5 ≤ σ.ac) (h6 : m6 ≤ σ.d) (h7 : m7 ≤ σ.abc)
      (hne : 0 < m4 + m5 + m6 + m7) :
      SMove σ ⟨σ.a + m5, σ.b + m6, σ.ab + m7, σ.c - m4, σ.ac - m5, σ.d - m6, σ.abc - m7⟩

/-- No move creates a column holding a pawn in row `A`. -/
lemma SMove.acols_le {σ τ : St} (h : SMove σ τ) : τ.acols ≤ σ.acols := by
  cases h <;> simp only [St.acols] <;> omega

/-! ## Column moves -/

lemma count_cons_erase (s : Pos) (x y z : Col) (hx : x ∈ s) :
    (y ::ₘ s.erase x).count z = s.count z - (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
  rw [Multiset.count_cons]
  by_cases hzx : z = x
  · subst hzx; simp [Multiset.count_erase_self]
  · simp [Multiset.count_erase_of_ne hzx, hzx]

lemma st_col (s : Pos) (x y : Col) (hx : x ∈ s) :
    st (y ::ₘ s.erase x) =
      ⟨s.count cA - (if cA = x then 1 else 0) + (if cA = y then 1 else 0),
       s.count cB - (if cB = x then 1 else 0) + (if cB = y then 1 else 0),
       s.count cAB - (if cAB = x then 1 else 0) + (if cAB = y then 1 else 0),
       s.count cC - (if cC = x then 1 else 0) + (if cC = y then 1 else 0),
       s.count cAC - (if cAC = x then 1 else 0) + (if cAC = y then 1 else 0),
       s.count cD - (if cD = x then 1 else 0) + (if cD = y then 1 else 0),
       s.count cABC - (if cABC = x then 1 else 0) + (if cABC = y then 1 else 0)⟩ := by
  simp only [st, count_cons_erase s x y _ hx]

theorem smove_of_col (s : Pos) (x y : Col) (hx : x ∈ s) (hyx : y ⊂ x) :
    SMove (st s) (st (y ::ₘ s.erase x)) := by
  have hc : 0 < s.count x := Multiset.count_pos.mpr hx
  rw [st_col s x y hx]
  rcases col_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases col_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd hyx (by decide)
  | (simp (config := {decide := true}) only [↓reduceIte, Nat.sub_zero, Nat.add_zero]
     first
     | exact SMove.colA hc | exact SMove.colB hc | exact SMove.colC hc | exact SMove.colD hc
     | exact SMove.colDB hc | exact SMove.colDC hc | exact SMove.colAB hc | exact SMove.colABA hc
     | exact SMove.colABB hc | exact SMove.colAC hc | exact SMove.colACA hc | exact SMove.colACC hc
     | exact SMove.colABC hc | exact SMove.colABCA hc | exact SMove.colABCB hc
     | exact SMove.colABCC hc | exact SMove.colABCAB hc | exact SMove.colABCAC hc
     | exact SMove.colABCD hc)

/-! ## Row moves -/

lemma count_eq_zero_of_row {T : Pos} {r : Fin 3} (hr : ∀ x ∈ T, r ∈ x) {z : Col} (hz : r ∉ z) :
    T.count z = 0 :=
  Multiset.count_eq_zero.mpr (fun h => hz (hr z h))

lemma count_map_erase {T : Pos} {r : Fin 3} (hr : ∀ x ∈ T, r ∈ x) (z : Col) :
    (T.map (fun x => x.erase r)).count z = if r ∈ z then 0 else T.count (insert r z) := by
  split_ifs with hz
  · rw [Multiset.count_eq_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp h
    simp at hz
  · rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
    congr 1
    apply Multiset.filter_congr
    intro a ha
    have hra := hr a ha
    constructor
    · rintro rfl; rw [Finset.insert_erase hra]
    · rintro rfl; rw [Finset.erase_insert hz]

lemma count_row (s T : Pos) (r : Fin 3) (hr : ∀ x ∈ T, r ∈ x) (z : Col) :
    (s - T + T.map (fun x => x.erase r)).count z =
      s.count z - T.count z + (if r ∈ z then 0 else T.count (insert r z)) := by
  rw [Multiset.count_add, Multiset.count_sub, count_map_erase hr]

lemma st_row (s T : Pos) (r : Fin 3) (hr : ∀ x ∈ T, r ∈ x) :
    st (s - T + T.map (fun x => x.erase r)) =
      ⟨s.count cA - T.count cA + (if r ∈ cA then 0 else T.count (insert r cA)),
       s.count cB - T.count cB + (if r ∈ cB then 0 else T.count (insert r cB)),
       s.count cAB - T.count cAB + (if r ∈ cAB then 0 else T.count (insert r cAB)),
       s.count cC - T.count cC + (if r ∈ cC then 0 else T.count (insert r cC)),
       s.count cAC - T.count cAC + (if r ∈ cAC then 0 else T.count (insert r cAC)),
       s.count cD - T.count cD + (if r ∈ cD then 0 else T.count (insert r cD)),
       s.count cABC - T.count cABC + (if r ∈ cABC then 0 else T.count (insert r cABC))⟩ := by
  simp only [st, count_row s T r hr]

/-- A nonempty row set contains a column of one of the four types through that row. -/
lemma row_pos {T : Pos} {r : Fin 3} (hr : ∀ x ∈ T, r ∈ x) (hne : T ≠ 0) :
    ∃ x ∈ T, r ∈ x := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨x, hx, hr x hx⟩

theorem smove_of_row (s T : Pos) (r : Fin 3) (hT : T ≤ s) (hne : T ≠ 0) (hr : ∀ x ∈ T, r ∈ x) :
    SMove (st s) (st (s - T + T.map (fun x => x.erase r))) := by
  rw [st_row s T r hr]
  have hle : ∀ z, T.count z ≤ s.count z := fun z => Multiset.count_le_of_le z hT
  obtain ⟨x, hxT, hrx⟩ := row_pos hr hne
  have hxpos : 0 < T.count x := Multiset.count_pos.mpr hxT
  have z0 : ∀ z, r ∉ z → T.count z = 0 := fun z hz => count_eq_zero_of_row hr hz
  fin_cases r
  · -- row A
    have e2 := z0 cB (by decide); have e4 := z0 cC (by decide); have e6 := z0 cD (by decide)
    simp (config := {decide := true}) only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    have hpos : 0 < T.count cA + T.count cAB + T.count cAC + T.count cABC := by
      rcases col_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hrx (by decide) | omega
    have := SMove.rowA (σ := st s) (T.count cA) (T.count cAB) (T.count cAC) (T.count cABC)
      (hle _) (hle _) (hle _) (hle _) hpos
    convert this using 1
    simp only [st, show insert (0 : Fin 3) cB = cAB by decide, show insert (0 : Fin 3) cC = cAC by decide,
      show insert (0 : Fin 3) cD = cABC by decide]
    ext <;> simp only <;> omega
  · -- row B
    have e1 := z0 cA (by decide); have e4 := z0 cC (by decide); have e5 := z0 cAC (by decide)
    simp (config := {decide := true}) only [Fin.mk_one, Fin.isValue, ↓reduceIte]
    have hpos : 0 < T.count cB + T.count cAB + T.count cD + T.count cABC := by
      rcases col_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hrx (by decide) | omega
    have := SMove.rowB (σ := st s) (T.count cB) (T.count cAB) (T.count cD) (T.count cABC)
      (hle _) (hle _) (hle _) (hle _) hpos
    convert this using 1
    simp only [st, show insert (1 : Fin 3) cA = cAB by decide, show insert (1 : Fin 3) cC = cD by decide,
      show insert (1 : Fin 3) cAC = cABC by decide]
    ext <;> simp only <;> omega
  · -- row C
    have e1 := z0 cA (by decide); have e2 := z0 cB (by decide); have e3 := z0 cAB (by decide)
    simp (config := {decide := true}) only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte]
    have hpos : 0 < T.count cC + T.count cAC + T.count cD + T.count cABC := by
      rcases col_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hrx (by decide) | omega
    have := SMove.rowC (σ := st s) (T.count cC) (T.count cAC) (T.count cD) (T.count cABC)
      (hle _) (hle _) (hle _) (hle _) hpos
    convert this using 1
    simp only [st, show insert (2 : Fin 3) cA = cAC by decide, show insert (2 : Fin 3) cB = cD by decide,
      show insert (2 : Fin 3) cAB = cABC by decide]
    ext <;> simp only <;> omega

theorem smove_of_move {s t : Pos} (h : Move s t) : SMove (st s) (st t) := by
  cases h with
  | col x y hx hyx => exact smove_of_col s x y hx hyx
  | row T r hT hne hr => exact smove_of_row s T r hT hne hr

/-! ## From count moves back to game moves -/

/-- The multiset with `m₁, m₂, m₃, m₄` copies of the columns `x₁, x₂, x₃, x₄`. -/
def rep4 (m1 m2 m3 m4 : ℕ) (x1 x2 x3 x4 : Col) : Pos :=
  Multiset.replicate m1 x1 + Multiset.replicate m2 x2 + Multiset.replicate m3 x3 +
    Multiset.replicate m4 x4

lemma count_rep4 (m1 m2 m3 m4 : ℕ) (x1 x2 x3 x4 z : Col) :
    (rep4 m1 m2 m3 m4 x1 x2 x3 x4).count z =
      (if z = x1 then m1 else 0) + (if z = x2 then m2 else 0) + (if z = x3 then m3 else 0) +
        (if z = x4 then m4 else 0) := by
  simp only [rep4, Multiset.count_add, Multiset.count_replicate]
  simp only [eq_comm]

lemma rep4_ne_zero {m1 m2 m3 m4 : ℕ} (x1 x2 x3 x4 : Col) (h : 0 < m1 + m2 + m3 + m4) :
    rep4 m1 m2 m3 m4 x1 x2 x3 x4 ≠ 0 := by
  intro h0
  have := congrArg Multiset.card h0
  simp only [rep4, Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
  omega

lemma rep4_row {m1 m2 m3 m4 : ℕ} {x1 x2 x3 x4 : Col} {r : Fin 3}
    (h1 : r ∈ x1) (h2 : r ∈ x2) (h3 : r ∈ x3) (h4 : r ∈ x4) :
    ∀ x ∈ rep4 m1 m2 m3 m4 x1 x2 x3 x4, r ∈ x := by
  intro x hx
  simp only [rep4, Multiset.mem_add, Multiset.mem_replicate] at hx
  rcases hx with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> assumption

lemma rep4_le (s : Pos) {m1 m2 m3 m4 : ℕ} {x1 x2 x3 x4 : Col}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (h1 : m1 ≤ s.count x1) (h2 : m2 ≤ s.count x2) (h3 : m3 ≤ s.count x3) (h4 : m4 ≤ s.count x4) :
    rep4 m1 m2 m3 m4 x1 x2 x3 x4 ≤ s := by
  rw [Multiset.le_iff_count]
  intro z
  rw [count_rep4]
  by_cases e1 : z = x1
  · subst e1; simp [h12, h13, h14, h1]
  by_cases e2 : z = x2
  · subst e2; simp [e1, h23, h24, h2]
  by_cases e3 : z = x3
  · subst e3; simp [e1, e2, h34, h3]
  by_cases e4 : z = x4
  · subst e4; simp [e1, e2, e3, h4]
  simp [e1, e2, e3, e4]

theorem exists_move_of_smove (s : Pos) {τ : St} (h : SMove (st s) τ) :
    ∃ t, Move s t ∧ st t = τ := by
  cases h with
  | rowA m1 m3 m5 m7 h1 h3 h5 h7 hne =>
    refine ⟨_, Move.row s (rep4 m1 m3 m5 m7 cA cAB cAC cABC) 0
      (rep4_le s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h5 h7)
      (rep4_ne_zero _ _ _ _ hne) (rep4_row (by decide) (by decide) (by decide) (by decide)), ?_⟩
    rw [st_row s _ 0 (rep4_row (by decide) (by decide) (by decide) (by decide))]
    simp (config := {decide := true}) only [count_rep4, ↓reduceIte, st]
    ext <;> simp only <;> omega
  | rowB m2 m3 m6 m7 h2 h3 h6 h7 hne =>
    refine ⟨_, Move.row s (rep4 m2 m3 m6 m7 cB cAB cD cABC) 1
      (rep4_le s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h6 h7)
      (rep4_ne_zero _ _ _ _ hne) (rep4_row (by decide) (by decide) (by decide) (by decide)), ?_⟩
    rw [st_row s _ 1 (rep4_row (by decide) (by decide) (by decide) (by decide))]
    simp (config := {decide := true}) only [count_rep4, ↓reduceIte, st]
    ext <;> simp only <;> omega
  | rowC m4 m5 m6 m7 h4 h5 h6 h7 hne =>
    refine ⟨_, Move.row s (rep4 m4 m5 m6 m7 cC cAC cD cABC) 2
      (rep4_le s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 h5 h6 h7)
      (rep4_ne_zero _ _ _ _ hne) (rep4_row (by decide) (by decide) (by decide) (by decide)), ?_⟩
    rw [st_row s _ 2 (rep4_row (by decide) (by decide) (by decide) (by decide))]
    simp (config := {decide := true}) only [count_rep4, ↓reduceIte, st]
    ext <;> simp only <;> omega
  | colA h =>
    refine ⟨_, Move.col s cA ∅ (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cA ∅ (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colB h =>
    refine ⟨_, Move.col s cB ∅ (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cB ∅ (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colC h =>
    refine ⟨_, Move.col s cC ∅ (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cC ∅ (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colD h =>
    refine ⟨_, Move.col s cD ∅ (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cD ∅ (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colDB h =>
    refine ⟨_, Move.col s cD cB (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cD cB (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colDC h =>
    refine ⟨_, Move.col s cD cC (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cD cC (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colAB h =>
    refine ⟨_, Move.col s cAB ∅ (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cAB ∅ (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colABA h =>
    refine ⟨_, Move.col s cAB cA (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cAB cA (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colABB h =>
    refine ⟨_, Move.col s cAB cB (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cAB cB (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colAC h =>
    refine ⟨_, Move.col s cAC ∅ (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cAC ∅ (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colACA h =>
    refine ⟨_, Move.col s cAC cA (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cAC cA (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colACC h =>
    refine ⟨_, Move.col s cAC cC (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cAC cC (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colABC h =>
    refine ⟨_, Move.col s cABC ∅ (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cABC ∅ (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colABCA h =>
    refine ⟨_, Move.col s cABC cA (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cABC cA (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colABCB h =>
    refine ⟨_, Move.col s cABC cB (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cABC cB (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colABCC h =>
    refine ⟨_, Move.col s cABC cC (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cABC cC (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colABCAB h =>
    refine ⟨_, Move.col s cABC cAB (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cABC cAB (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colABCAC h =>
    refine ⟨_, Move.col s cABC cAC (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cABC cAC (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega
  | colABCD h =>
    refine ⟨_, Move.col s cABC cD (Multiset.count_pos.mp h) (by decide), ?_⟩
    rw [st_col s cABC cD (Multiset.count_pos.mp h)]
    simp (config := {decide := true}) only [↓reduceIte, st]
    ext <;> simp only <;> omega

/-- Positions with at most three columns holding a pawn in row `A`: closed under moves. -/
def U (s : Pos) : Prop := (st s).acols ≤ 3

lemma U_of_move {s t : Pos} (hs : U s) (h : Move s t) : U t :=
  le_trans (smove_of_move h).acols_le hs

end Pawns186096

/-- `omega` after reducing projections of explicit count records. -/
macro "st_omega" : tactic => `(tactic| ((try dsimp only at *) <;> omega))
