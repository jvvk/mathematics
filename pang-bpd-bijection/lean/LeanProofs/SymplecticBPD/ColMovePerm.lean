import LeanProofs.SymplecticBPD.ColMove
import LeanProofs.SymplecticBPD.Uniq

/-!
# The permutation under the column move

The labels of `colMove g x y x1` are the old labels with columns `y` and `y+1` exchanged inside the strip
(rows `x..x1-1`), a relabelling `f` applied to every edge above row `x1` and to row `x1` right of column `y`, and three
edges of the strip rewritten. `f` is the identity in case (i) and the transposition of the two pipes meeting at
`(x1, y)`, `(x1, y+1)` in case (ii). `mv_sol` checks the local equations; `sol_unique'` then identifies the labels.
-/

namespace SymplecticBPD

theorem topOut_map {f : ℕ → ℕ} (hf : f 0 = 0) (t : Tile) (b l : ℕ) :
    topOut t (f b) (f l) = f (topOut t b l) := by
  cases t <;> simp [topOut, hf]

theorem rgtOut_map {f : ℕ → ℕ} (hf : f 0 = 0) (t : Tile) (b l : ℕ) :
    rgtOut t (f b) (f l) = f (rgtOut t b l) := by
  cases t <;> simp [rgtOut, hf]

section
variable (n : ℕ) (g : Grid) (x y x1 : ℕ) (f : ℕ → ℕ)

/-- Candidate bottom-edge labels of the moved grid. -/
def mvV (i j : ℕ) : ℕ :=
  if x ≤ i ∧ i < x1 ∧ j = y then f (labV n g i (y + 1))
  else if x ≤ i ∧ i < x1 ∧ j = y + 1 then f (labV n g i y)
  else if i < x1 then f (labV n g i j) else labV n g i j

/-- Candidate right-edge labels of the moved grid. -/
def mvH (i j : ℕ) : ℕ :=
  if x < i ∧ i < x1 ∧ j = y then f (labH n g i (y - 1))
  else if i = x ∧ j = y then f (labV n g x (y + 1))
  else if i = x1 ∧ j = y then 0
  else if i < x1 ∨ (i = x1 ∧ y + 1 ≤ j) then f (labH n g i j) else labH n g i j

end

section
variable {n : ℕ} {g : Grid} {x y x1 : ℕ} {f : ℕ → ℕ}

theorem mvV_strip_y {i : ℕ} (h1 : x ≤ i) (h2 : i < x1) : mvV n g x y x1 f i y = f (labV n g i (y + 1)) := by
  unfold mvV; split_ifs <;> first | rfl | (exfalso; omega)

theorem mvV_strip_y1 {i : ℕ} (h1 : x ≤ i) (h2 : i < x1) : mvV n g x y x1 f i (y + 1) = f (labV n g i y) := by
  unfold mvV; split_ifs <;> first | rfl | (exfalso; omega)

theorem mvV_out {i j : ℕ} (h2 : i < x1) (h : i < x ∨ (j ≠ y ∧ j ≠ y + 1)) :
    mvV n g x y x1 f i j = f (labV n g i j) := by
  unfold mvV; split_ifs <;> first | rfl | (exfalso; omega)

theorem mvV_low {i j : ℕ} (h : x1 ≤ i) : mvV n g x y x1 f i j = labV n g i j := by
  unfold mvV; split_ifs <;> first | rfl | (exfalso; omega)

theorem mvH_mid_y {i : ℕ} (h1 : x < i) (h2 : i < x1) : mvH n g x y x1 f i y = f (labH n g i (y - 1)) := by
  unfold mvH; split_ifs <;> first | rfl | (exfalso; omega)

theorem mvH_x_y (h : x < x1) : mvH n g x y x1 f x y = f (labV n g x (y + 1)) := by
  unfold mvH; split_ifs <;> first | rfl | (exfalso; omega)

theorem mvH_x1_y (h : x < x1) : mvH n g x y x1 f x1 y = 0 := by
  have h1 : ¬ x1 = x := by omega
  simp [mvH, h1]

theorem mvH_out {i j : ℕ} (h2 : i < x1) (h : i < x ∨ j ≠ y) : mvH n g x y x1 f i j = f (labH n g i j) := by
  unfold mvH; split_ifs <;> first | rfl | (exfalso; omega)

theorem mvH_x1_hi {j : ℕ} (h : x < x1) (hj : y + 1 ≤ j) : mvH n g x y x1 f x1 j = f (labH n g x1 j) := by
  unfold mvH; split_ifs <;> first | rfl | (exfalso; omega)

theorem mvH_x1_lo {j : ℕ} (h : x < x1) (hj : j < y) : mvH n g x y x1 f x1 j = labH n g x1 j := by
  unfold mvH; split_ifs <;> first | rfl | (exfalso; omega)

theorem mvH_low {i j : ℕ} (hx : x < x1) (h : x1 < i) : mvH n g x y x1 f i j = labH n g i j := by
  unfold mvH; split_ifs <;> first | rfl | (exfalso; omega)

/-- The candidate labels solve the label equations of the moved grid. -/
theorem mv_sol (hs : MoveSetup n g x y x1) (hg : IsBPD n g) (hf0 : f 0 = 0)
    (hrow : ∀ j, j < y → f (labV n g (x1 - 1) j) = labV n g (x1 - 1) j)
    (hrow2 : ∀ j, y + 2 ≤ j → j ≤ n → f (labV n g x1 j) = labV n g x1 j)
    (hA : g x1 (y + 1) = .j → f (labH n g x1 y) = labH n g x1 y)
    (hB : g x1 (y + 1) = .cross →
      f (labV n g x1 (y + 1)) = labV n g x1 y ∧ f (labV n g x1 y) = labV n g x1 (y + 1)) :
    LabelSol n (colMove g x y x1) (mvV n g x y x1 f) (mvH n g x y x1 f) := by
  have hL := lab_sol n g
  have hx := hs.hx
  have hxx1 := hs.hxx1
  have hx1n := hs.hx1n
  have hy := hs.hy
  have hyn := hs.hyn
  refine ⟨fun j _ => by rw [mvV_low hx1n]; exact labV_of_le g j le_rfl, ?_, ?_, ?_⟩
  · -- left boundary
    intro i _
    rcases lt_trichotomy i x1 with h | rfl | h
    · rw [mvH_out h (Or.inr (by omega)), labH_zero, hf0]
    · rw [mvH_x1_lo hxx1 (by omega), labH_zero]
    · rw [mvH_low hxx1 h, labH_zero]
  · -- top outputs
    intro i j hi hin hjn
    have hT := hL.top i j hi hin hjn
    rcases lt_or_ge i x with hix | hix
    · rw [colMove_other_row hxx1 (Or.inl hix), mvV_out (by omega) (Or.inl (by omega)), mvV_out (by omega) (Or.inl hix),
        mvH_out (by omega) (Or.inl hix), topOut_map hf0, hT]
    rcases lt_trichotomy i x1 with hi1 | rfl | hi1
    · -- the strip rows
      rcases eq_or_lt_of_le hix with rfl | hix'
      · -- row x
        by_cases hjy : j = y
        · subst hjy
          rw [colMove_x_y, mvV_out (by omega) (Or.inl (by omega))]
          rw [hT, hs.blank]; simp [topOut, hf0]
        by_cases hjy1 : j = y + 1
        · subst hjy1
          have hT' := hT
          rw [Nat.add_sub_cancel] at hT'
          rw [colMove_x_y1, mvV_out (by omega) (Or.inl (by omega)), mvV_strip_y1 le_rfl hi1, Nat.add_sub_cancel,
            mvH_x_y hxx1, hT']
          rcases hs.top with h | h <;> rw [h] <;> simp [topOut, hf0]
        rw [colMove_other_col hjy hjy1, mvV_out (by omega) (Or.inl (by omega)), mvV_out hi1 (Or.inr ⟨hjy, hjy1⟩),
          mvH_out hi1 (Or.inr (by omega)), topOut_map hf0, hT]
      · -- rows strictly between
        by_cases hjy : j = y
        · subst hjy
          rw [colMove_mid_y hix' hi1, mvV_strip_y (by omega) (by omega), mvV_strip_y (by omega) hi1,
            mvH_out hi1 (Or.inr (by omega))]
          have h2 := hL.top i (j + 1) hi hin (by omega)
          rcases hs.mid i hix' hi1 with h | h <;> rw [h] at h2 <;> split_ifs <;> simp [topOut, h2]
        by_cases hjy1 : j = y + 1
        · subst hjy1
          rw [colMove_mid_y1 hix' hi1, mvV_strip_y1 (by omega) (by omega), mvV_strip_y1 (by omega) hi1,
            Nat.add_sub_cancel, mvH_mid_y hix' hi1, topOut_map hf0, ← hL.top i y hi hin (by omega)]
        rw [colMove_other_col hjy hjy1, mvV_out (by omega) (Or.inr ⟨hjy, hjy1⟩), mvV_out hi1 (Or.inr ⟨hjy, hjy1⟩),
          mvH_out hi1 (Or.inr (by omega)), topOut_map hf0, hT]
    · -- row x1
      rw [mvV_low le_rfl]
      rcases lt_or_ge j y with hjy | hjy
      · rw [colMove_other_col (by omega) (by omega), mvV_out (by omega) (Or.inr ⟨by omega, by omega⟩),
          mvH_x1_lo hxx1 (by omega), hrow j hjy, hT]
      obtain rfl | hjy : j = y ∨ y < j := by omega
      · rw [colMove_x1_y hxx1, mvV_strip_y (by omega) (by omega), mvH_x1_lo hxx1 (by omega)]
        have h2 := hL.top i (j + 1) hi hin (by omega)
        have h3 := hL.rgt i j (by omega) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at h2
        rcases hs.bot with ⟨hj1, hb | hb⟩ | ⟨hj1, hb⟩
        · rw [h2, hj1]; simp only [topOut]; rw [hA hj1, h3, hb]; simp [rgtOut]
        · rw [h2, hj1]; simp only [topOut]; rw [hA hj1, h3, hb]; simp [rgtOut]
        · rw [h2, hj1]; simp only [topOut]; rw [(hB hj1).1, hb]
      obtain rfl | hjy : j = y + 1 ∨ y + 1 < j := by omega
      · rw [colMove_x1_y1 hxx1, mvV_strip_y1 (by omega) (by omega), Nat.add_sub_cancel, mvH_x1_y hxx1]
        have h2 := hL.top i y hi hin (by omega)
        rcases hs.bot with ⟨hj1, hb | hb⟩ | ⟨hj1, hb⟩ <;> rw [h2, hb, hj1] <;> simp [topOut, hf0]
      · rw [colMove_other_col (by omega) (by omega), mvV_out (by omega) (Or.inr ⟨by omega, by omega⟩),
          mvH_x1_hi hxx1 (by omega), ← hrow2 j (by omega) hjn, topOut_map hf0, hT]
    · rw [colMove_other_row hxx1 (Or.inr hi1), mvV_low (by omega), mvV_low (by omega), mvH_low hxx1 hi1, hT]
  · -- right outputs
    intro i j hin hj hjn
    have hR := hL.rgt i j hin hj hjn
    rcases lt_or_ge i x with hix | hix
    · rw [colMove_other_row hxx1 (Or.inl hix), mvV_out (by omega) (Or.inl hix), mvH_out (by omega) (Or.inl hix),
        mvH_out (by omega) (Or.inl hix), rgtOut_map hf0, hR]
    rcases lt_trichotomy i x1 with hi1 | rfl | hi1
    · rcases eq_or_lt_of_le hix with rfl | hix'
      · -- row x
        by_cases hjy : j = y
        · subst hjy
          rw [colMove_x_y, mvH_x_y hxx1, mvV_strip_y le_rfl hi1]; simp [rgtOut]
        by_cases hjy1 : j = y + 1
        · subst hjy1
          rw [colMove_x_y1, mvH_out hi1 (Or.inr (by omega)), mvV_strip_y1 le_rfl hi1, Nat.add_sub_cancel,
            mvH_x_y hxx1, hR]
          rcases hs.top with h | h <;> rw [h] <;> simp [rgtOut, hf0]
        rw [colMove_other_col hjy hjy1, mvH_out hi1 (Or.inr hjy), mvV_out hi1 (Or.inr ⟨hjy, hjy1⟩),
          mvH_out hi1 (Or.inr (by omega)), rgtOut_map hf0, hR]
      · by_cases hjy : j = y
        · subst hjy
          rw [colMove_mid_y hix' hi1, mvH_mid_y hix' hi1, mvV_strip_y (by omega) hi1, mvH_out hi1 (Or.inr (by omega))]
          split_ifs with hl
          · simp [rgtOut]
          · have h0 : labH n g i (j - 1) = 0 := by
              rcases Nat.lt_or_ge 1 j with hj2 | hj2
              · apply labH_eq_zero
                have := hg.hmatch i (j - 1) (by omega) (by omega) (by omega) (by omega)
                rw [show j - 1 + 1 = j by omega] at this
                simpa [hl] using this
              · rw [show j - 1 = 0 by omega, labH_zero]
            simp [rgtOut, h0, hf0]
        by_cases hjy1 : j = y + 1
        · subst hjy1
          rw [colMove_mid_y1 hix' hi1, mvH_out hi1 (Or.inr (by omega)), mvV_strip_y1 (by omega) hi1,
            Nat.add_sub_cancel, mvH_mid_y hix' hi1, rgtOut_map hf0, ← hL.rgt i y hin (by omega) (by omega), hR,
            Nat.add_sub_cancel]
          rcases hs.mid i hix' hi1 with h | h
          · have h0 : labH n g i y = 0 := by
              apply labH_eq_zero
              rw [hs.mid_rgt hg hix' hi1, h]; rfl
            rw [h, h0]; rfl
          · rw [h]; rfl
        rw [colMove_other_col hjy hjy1, mvH_out hi1 (Or.inr hjy), mvV_out hi1 (Or.inr ⟨hjy, hjy1⟩),
          mvH_out hi1 (Or.inr (by omega)), rgtOut_map hf0, hR]
    · -- row x1
      rw [mvV_low le_rfl]
      rcases lt_or_ge j y with hjy | hjy
      · rw [colMove_other_col (by omega) (by omega), mvH_x1_lo hxx1 hjy, mvH_x1_lo hxx1 (by omega), hR]
      obtain rfl | hjy : j = y ∨ y < j := by omega
      · rw [colMove_x1_y hxx1, mvH_x1_y hxx1]
        rcases hs.bot with ⟨_, hb | hb⟩ | ⟨_, hb⟩ <;> rw [hb] <;> rfl
      obtain rfl | hjy : j = y + 1 ∨ y + 1 < j := by omega
      · rw [colMove_x1_y1 hxx1, mvH_x1_hi hxx1 le_rfl, Nat.add_sub_cancel, mvH_x1_y hxx1, hR, Nat.add_sub_cancel]
        rcases hs.bot with ⟨hj1, hb | hb⟩ | ⟨hj1, hb⟩
        · rw [hj1]; simp [rgtOut, hf0]
        · rw [hj1]; simp [rgtOut, hf0]
        · rw [hj1, hL.rgt i y (by omega) (by omega) (by omega), hb]; simp only [rgtOut]; rw [(hB hj1).2]
      · rw [colMove_other_col (by omega) (by omega), mvH_x1_hi hxx1 (by omega), mvH_x1_hi hxx1 (by omega),
          ← hrow2 j (by omega) hjn, rgtOut_map hf0, hR]
    · rw [colMove_other_row hxx1 (Or.inr hi1), mvV_low (by omega), mvH_low hxx1 hi1, mvH_low hxx1 hi1, hR]

/-- Exit pipes of the moved grid, for any admissible relabelling `f`. -/
theorem w_colMove (hs : MoveSetup n g x y x1) (hg : IsBPD n g) (hf0 : f 0 = 0)
    (hrow : ∀ j, j < y → f (labV n g (x1 - 1) j) = labV n g (x1 - 1) j)
    (hrow2 : ∀ j, y + 2 ≤ j → j ≤ n → f (labV n g x1 j) = labV n g x1 j)
    (hA : g x1 (y + 1) = .j → f (labH n g x1 y) = labH n g x1 y)
    (hB : g x1 (y + 1) = .cross →
      f (labV n g x1 (y + 1)) = labV n g x1 y ∧ f (labV n g x1 y) = labV n g x1 (y + 1))
    {i : ℕ} (hi : i ≤ n) : w n (colMove g x y x1) i = if i ≤ x1 then f (w n g i) else w n g i := by
  have hyn := hs.hyn
  have hxx1 := hs.hxx1
  unfold w
  rw [← (sol_unique' (mv_sol hs hg hf0 hrow hrow2 hA hB) hi le_rfl).2]
  rcases lt_trichotomy i x1 with h | rfl | h
  · rw [mvH_out h (Or.inr (by omega)), if_pos h.le]
  · rw [mvH_x1_hi hxx1 (by omega), if_pos le_rfl]
  · rw [mvH_low hxx1 h, if_neg (by omega)]

end

/-! ## Distinct pipes on one frontier -/

theorem nz_front_nodup {n : ℕ} {g : Grid} (hg : IsBPD n g) (hn : 2 ≤ n) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : j ≤ n) : (nz (front n g i j)).Nodup := by
  have h0 := inv_all hg (c := 1) (d := 2) le_rfl (by omega) (by omega) hn (by omega) (n - i) i (by omega) hi
  exact (inv_row hg le_rfl (by omega) (by omega) hn (by omega) hi hin h0 j hj).1.nodup_iff.mpr List.nodup_range'

theorem ne_of_nodup_nz_append {A B : List ℕ} (h : (nz (A ++ B)).Nodup) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B)
    (h0 : a ≠ 0) : a ≠ b := by
  rintro rfl
  rw [nz_append] at h
  have h1 : a ∈ nz A := by simp [nz, ha, h0]
  have h2 : a ∈ nz B := by simp [nz, hb, h0]
  exact List.disjoint_of_nodup_append h h1 h2

theorem ne_of_nodup_nz_map {φ : ℕ → ℕ} {L : List ℕ} (h : (nz (L.map φ)).Nodup) {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) (h0 : φ a ≠ 0) : φ a ≠ φ b := by
  intro he
  unfold nz at h
  rw [List.filter_map] at h
  exact hab (List.inj_on_of_nodup_map h (by simp [ha, h0]) (by simp [hb, ← he, h0]) he)

section
variable {n : ℕ} {g : Grid} {x y x1 : ℕ}

/-- In case (ii) the pipes `q` (bottom of `(x1, y)`) and `p` (bottom of `(x1, y+1)`) differ from every other pipe on
the frontier through row `x1`. -/
theorem MoveSetup.front_facts (hs : MoveSetup n g x y x1) (hg : IsBPD n g) :
    (∀ j, 1 ≤ j → j < y → labV n g (x1 - 1) j ≠ 0 →
      labV n g (x1 - 1) j ≠ labV n g x1 (y + 1) ∧ labV n g (x1 - 1) j ≠ labV n g x1 y) ∧
    (∀ j, y + 2 ≤ j → j ≤ n → labV n g x1 j ≠ 0 →
      labV n g x1 j ≠ labV n g x1 (y + 1) ∧ labV n g x1 j ≠ labV n g x1 y) ∧
    (∀ k, x1 < k → k ≤ n → labV n g x1 (y + 1) ≠ 0 → labV n g x1 y ≠ 0 →
      w n g k ≠ labV n g x1 (y + 1) ∧ w n g k ≠ labV n g x1 y) := by
  have hx := hs.hx
  have hxx1 := hs.hxx1
  have hx1n := hs.hx1n
  have hy := hs.hy
  have hyn := hs.hyn
  have N := nz_front_nodup hg (by omega) (i := x1) (j := y - 1) (by omega) hx1n (by omega)
  set A := (List.range' 1 (y - 1)).map (fun k => labV n g (x1 - 1) k) with hA
  set Bm := (List.range' y (n - (y - 1))).map (fun k => labV n g x1 k) with hBm
  set C := (List.range' (x1 + 1) (n - x1)).map (w n g) with hC
  have hF : front n g x1 (y - 1) = A ++ labH n g x1 (y - 1) :: (Bm ++ C) := by
    simp only [front, hA, hBm, hC, show y - 1 + 1 = y by omega]
  rw [hF] at N
  have memB : ∀ k, y ≤ k → k ≤ n → labV n g x1 k ∈ Bm := fun k h1 h2 =>
    List.mem_map.2 ⟨k, List.mem_range'_1.2 ⟨h1, by omega⟩, rfl⟩
  have NB : (nz ((List.range' y (n - (y - 1))).map (fun k => labV n g x1 k))).Nodup := by
    refine N.sublist (List.Sublist.filter _ ?_)
    exact ((List.sublist_append_left Bm C).cons _).trans (List.sublist_append_right A _)
  refine ⟨fun j h1 h2 h0 => ⟨?_, ?_⟩, fun j h1 h2 h0 => ⟨?_, ?_⟩, fun k h1 h2 hp hq => ⟨?_, ?_⟩⟩
  · exact ne_of_nodup_nz_append N (List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨h1, by omega⟩, rfl⟩)
      (List.mem_cons_of_mem _ (List.mem_append_left _ (memB _ (by omega) (by omega)))) h0
  · exact ne_of_nodup_nz_append N (List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨h1, by omega⟩, rfl⟩)
      (List.mem_cons_of_mem _ (List.mem_append_left _ (memB _ le_rfl (by omega)))) h0
  · exact ne_of_nodup_nz_map NB (List.mem_range'_1.2 ⟨by omega, by omega⟩)
      (List.mem_range'_1.2 ⟨by omega, by omega⟩) (by omega) h0
  · exact ne_of_nodup_nz_map NB (List.mem_range'_1.2 ⟨by omega, by omega⟩)
      (List.mem_range'_1.2 ⟨by omega, by omega⟩) (by omega) h0
  · have N' : (nz ((A ++ labH n g x1 (y - 1) :: Bm) ++ C)).Nodup := by simpa using N
    exact (ne_of_nodup_nz_append N' (List.mem_append_right _ (List.mem_cons_of_mem _ (memB _ (by omega) (by omega))))
      (List.mem_map.2 ⟨k, List.mem_range'_1.2 ⟨by omega, by omega⟩, rfl⟩) hp).symm
  · have N' : (nz ((A ++ labH n g x1 (y - 1) :: Bm) ++ C)).Nodup := by simpa using N
    exact (ne_of_nodup_nz_append N' (List.mem_append_right _ (List.mem_cons_of_mem _ (memB _ le_rfl (by omega))))
      (List.mem_map.2 ⟨k, List.mem_range'_1.2 ⟨by omega, by omega⟩, rfl⟩) hq).symm

/-- **Lemma A, permutation, case (i).** A non-final column move leaves the exit pipes unchanged. -/
theorem MoveSetup.w_colMove_i (hs : MoveSetup n g x y x1) (hg : IsBPD n g) (hj : g x1 (y + 1) = .j) {i : ℕ}
    (hi : i ≤ n) : w n (colMove g x y x1) i = w n g i := by
  rw [w_colMove (f := id) hs hg rfl (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun h => by rw [hj] at h; cases h) hi]
  split_ifs <;> rfl

/-- **Lemma A, permutation, case (ii).** The final column move exchanges the pipes `q`, `p` entering `(x1, y)` and
`(x1, y+1)` from below: the new exit pipe of each row is the old one composed with the transposition `(p q)`. -/
theorem MoveSetup.w_colMove_ii (hs : MoveSetup n g x y x1) (hg : IsBPD n g) (hc : g x1 (y + 1) = .cross) {i : ℕ}
    (hin : i ≤ n) :
    w n (colMove g x y x1) i = Equiv.swap (labV n g x1 (y + 1)) (labV n g x1 y) (w n g i) := by
  have hx := hs.hx
  have hxx1 := hs.hxx1
  have hx1n := hs.hx1n
  have hy := hs.hy
  have hyn := hs.hyn
  have hr : g x1 y = .r := by
    rcases hs.bot with ⟨h, _⟩ | ⟨_, h⟩
    · rw [hc] at h; cases h
    · exact h
  have hp : labV n g x1 (y + 1) ≠ 0 := by
    have := labV_range hg (by omega) hx1n (j := y + 1) (by omega) (by omega) (by rw [hc]; rfl); omega
  have hq : labV n g x1 y ≠ 0 := by
    have := labV_range hg (by omega) hx1n (j := y) hy (by omega) (by rw [hr]; rfl); omega
  obtain ⟨F1, F2, F3⟩ := hs.front_facts hg
  have hfix : ∀ a, a = 0 ∨ (a ≠ labV n g x1 (y + 1) ∧ a ≠ labV n g x1 y) →
      Equiv.swap (labV n g x1 (y + 1)) (labV n g x1 y) a = a := by
    rintro a (rfl | ⟨h1, h2⟩)
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hp) (Ne.symm hq)
    · exact Equiv.swap_apply_of_ne_of_ne h1 h2
  rw [w_colMove (f := Equiv.swap (labV n g x1 (y + 1)) (labV n g x1 y)) hs hg (hfix 0 (Or.inl rfl)) ?_ ?_
    (fun h => by rw [hc] at h; cases h) (fun _ => ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _⟩) hin]
  · split_ifs with h
    · rfl
    · exact (hfix _ (Or.inr (F3 i (by omega) hin hp hq))).symm
  · intro j hj
    apply hfix
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact Or.inl (labV_col0' n g _)
    by_cases h0 : labV n g (x1 - 1) j = 0
    · exact Or.inl h0
    · exact Or.inr (F1 j hj0 hj h0)
  · intro j h1 h2
    apply hfix
    by_cases h0 : labV n g x1 j = 0
    · exact Or.inl h0
    · exact Or.inr (F2 j h1 h2 h0)

end

end SymplecticBPD
