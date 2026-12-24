-- Copyright (c) 2026 Vít Plánočka. MIT license, see NOTICE.md.
import SawBound.Factorization
namespace SawBound

open List

/-! ## Part 1 — vertices by index -/

@[simp] theorem endX_nil : endX ([] : List Step) = 0 := by
  simp [endX_eq_endPt]

/-- The `x`-coordinate of the `i`-th vertex of `w`; vertex `0` is the origin. -/
def xAt (w : List Step) (i : ℕ) : ℤ := endX (w.take i)

@[simp] theorem xAt_zero (w : List Step) : xAt w 0 = 0 := by simp [xAt]

@[simp] theorem xAt_length (w : List Step) : xAt w w.length = endX w := by simp [xAt]

theorem getElem_path (w : List Step) (j : ℕ) (hj : j < (path w).length) :
    (path w)[j] = endPt (w.take j) := by
  have hjw : j ≤ w.length := by rw [path_length] at hj; omega
  have hu : (w.take j).length = j := by rw [List.length_take]; omega
  have hlen : (path (w.take j)).length = j + 1 := by rw [path_length, hu]
  have hsplit : path w
      = path (w.take j) ++ (path (w.drop j)).tail.map (· + endPt (w.take j)) := by
    conv_lhs => rw [← List.take_append_drop j w]
    exact path_append _ _
  have hlt : j < (path (w.take j)).length := by omega
  have hlast : (path (w.take j))[j]'hlt = endPt (w.take j) := by
    have h := getLast_path (w.take j) (path_ne_nil _)
    rw [List.getLast_eq_getElem] at h
    simp only [hlen, Nat.add_sub_cancel] at h
    exact h
  rw [List.getElem_of_eq hsplit hj, List.getElem_append_left hlt, hlast]

theorem mem_path_tail_iff {w : List Step} {r : ℤ × ℤ} :
    r ∈ (path w).tail ↔ ∃ j, 0 < j ∧ j ≤ w.length ∧ r = endPt (w.take j) := by
  constructor
  · intro h
    obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp h
    have hklen : k < (path w).length - 1 := by
      simpa [List.length_tail] using hk
    have hk1 : k + 1 < (path w).length := by omega
    refine ⟨k + 1, by omega, ?_, ?_⟩
    · rw [path_length] at hk1; omega
    · rw [← hkr, List.getElem_tail, getElem_path w (k + 1) hk1]
  · rintro ⟨j, hj0, hjw, rfl⟩
    have hj : j < (path w).length := by rw [path_length]; omega
    have h1 : j - 1 < (path w).tail.length := by
      rw [List.length_tail, path_length]; omega
    refine List.mem_iff_getElem.mpr ⟨j - 1, h1, ?_⟩
    have h2 : j - 1 + 1 = j := by omega
    rw [List.getElem_tail]
    simp only [h2]
    exact (getElem_path w j hj)

/-! ## Part 2 — steps, suffixes, and the crossing count -/

theorem endX_singleton (s : Step) : endX [s] = s.delta.1 := by cases s <;> decide

theorem delta_fst_bounds (s : Step) : -1 ≤ s.delta.1 ∧ s.delta.1 ≤ 1 := by
  cases s <;> decide

theorem take_succ_eq (w : List Step) (i : ℕ) (hi : i < w.length) :
    w.take (i + 1) = w.take i ++ [w[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

theorem xAt_succ_bounds (w : List Step) (i : ℕ) (hi : i < w.length) :
    xAt w i - 1 ≤ xAt w (i + 1) ∧ xAt w (i + 1) ≤ xAt w i + 1 := by
  have h := take_succ_eq w i hi
  have hd := delta_fst_bounds w[i]
  unfold xAt
  rw [h, endX_append, endX_singleton]
  omega

theorem endX_drop_take (w : List Step) (m j : ℕ) :
    endX ((w.drop m).take j) = xAt w (m + j) - xAt w m := by
  unfold xAt
  rw [List.take_add, endX_append]
  omega

/-- `w` crosses the half-integer level `y + 1/2` on its `i`-th edge. -/
def CrossesAt (w : List Step) (y : ℤ) (i : ℕ) : Prop :=
  (xAt w i = y ∧ xAt w (i + 1) = y + 1) ∨ (xAt w i = y + 1 ∧ xAt w (i + 1) = y)

instance (w : List Step) (y : ℤ) (i : ℕ) : Decidable (CrossesAt w y i) := by
  unfold CrossesAt; infer_instance

/-- The set of edges of `w` that cross the level `y + 1/2`. -/
def crossSet (w : List Step) (y : ℤ) : Finset ℕ :=
  (Finset.range w.length).filter (CrossesAt w y)

theorem mem_crossSet {w : List Step} {y : ℤ} {i : ℕ} :
    i ∈ crossSet w y ↔ i < w.length ∧ CrossesAt w y i := by
  simp [crossSet]

/-- The number of edges of `w` crossing the level `y + 1/2`. -/
def crossings (w : List Step) (y : ℤ) : ℕ := (crossSet w y).card

/-- Some interior level `y + 1/2`, `1 ≤ y ≤ endX w - 1`, is crossed exactly once. -/
def HasInteriorSingleCut (w : List Step) : Prop :=
  ∃ y : ℤ, 1 ≤ y ∧ y ≤ endX w - 1 ∧ crossings w y = 1

/-- The `Bool`-valued form used by the exhaustive machine check in `CutCheck.lean`. -/
def hasInteriorSingleCut (w : List Step) : Bool :=
  (List.range (endX w - 1).toNat).any (fun k => crossings w ((k : ℤ) + 1) == 1)

theorem hasInteriorSingleCut_iff (w : List Step) :
    hasInteriorSingleCut w = true ↔ HasInteriorSingleCut w := by
  unfold hasInteriorSingleCut HasInteriorSingleCut
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hc⟩
    rw [List.mem_range] at hk
    refine ⟨(k : ℤ) + 1, by omega, by omega, by simpa using hc⟩
  · rintro ⟨y, hy1, hy2, hc⟩
    refine ⟨(y - 1).toNat, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · have : ((y - 1).toNat : ℤ) + 1 = y := by omega
      rw [this]
      simpa using hc

/-! ## Part 3 — the separation lemma -/

/-- The walk crosses every interior level at least once, at a first index.  This half
needs no uniqueness hypothesis. -/
theorem exists_firstCrossing {w : List Step} {y : ℤ} (hy0 : 0 ≤ y) (hend : y + 1 ≤ endX w) :
    ∃ m, m < w.length ∧ xAt w m = y ∧ xAt w (m + 1) = y + 1 ∧
      (∀ j, j ≤ m → xAt w j ≤ y) := by
  have hP : ∃ j, j ≤ w.length ∧ y + 1 ≤ xAt w j := ⟨w.length, le_refl _, by simpa using hend⟩
  obtain ⟨hile, hihigh⟩ : Nat.find hP ≤ w.length ∧ y + 1 ≤ xAt w (Nat.find hP) :=
    Nat.find_spec hP
  set i := Nat.find hP with hidef
  have hlow : ∀ j, j < i → xAt w j ≤ y := by
    intro j hj
    have hjle : j ≤ w.length := by omega
    have hnot := Nat.find_min hP hj
    by_contra hc
    exact hnot ⟨hjle, by omega⟩
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, xAt_zero] at hihigh; omega
    · exact h
  have hm1 : i - 1 + 1 = i := by omega
  have hmlt : i - 1 < w.length := by omega
  have hmlow : xAt w (i - 1) ≤ y := hlow _ (by omega)
  have hstep := xAt_succ_bounds w (i - 1) hmlt
  rw [hm1] at hstep
  exact ⟨i - 1, hmlt, by omega, by rw [hm1]; omega, fun j hj => hlow j (by omega)⟩

/-- Every interior level is crossed **at least once**.  With the parity of the crossing
count (always odd for an interior level of a bridge) this is why the `x`-sweep of campaign
item E can filter on `C_k ≥ 3`: see `isIrredBridge_iff_two_le_crossings`. -/
theorem one_le_crossings {w : List Step} {y : ℤ} (hy0 : 0 ≤ y) (hend : y + 1 ≤ endX w) :
    1 ≤ crossings w y := by
  obtain ⟨m, hmlt, hmy, hmy1, _⟩ := exists_firstCrossing hy0 hend
  exact Finset.card_pos.mpr ⟨m, mem_crossSet.mpr ⟨hmlt, Or.inl ⟨hmy, hmy1⟩⟩⟩

/-- **Separation.**  If the level `y + 1/2` is interior (`1 ≤ y` and the walk ends at
`x ≥ y + 1`) and is crossed by *exactly one* edge, then that edge splits the index range:
every vertex up to it is at `x ≤ y` and every vertex after it is at `x ≥ y + 1`.

The hypothesis `1 ≤ y` is load-bearing and is exactly the exclusion of the level `y = 0`
flagged in `ARCHITECTURE.md`: `y = 0` puts the cut at index `0`, i.e. an empty prefix.  It
is used in the step `hm0`. -/
theorem exists_separator {w : List Step} {y : ℤ}
    (hy1 : 1 ≤ y) (hend : y + 1 ≤ endX w) (hcr : crossings w y = 1) :
    ∃ m, 0 < m ∧ m < w.length ∧ xAt w m = y ∧ xAt w (m + 1) = y + 1 ∧
      (∀ j, j ≤ m → xAt w j ≤ y) ∧
      (∀ j, m < j → j ≤ w.length → y + 1 ≤ xAt w j) := by
  have hone : ∀ p ∈ crossSet w y, ∀ q ∈ crossSet w y, p = q :=
    Finset.card_le_one.mp (le_of_eq hcr)
  obtain ⟨m, hmlt, hmy, hmy1, hlow⟩ := exists_firstCrossing (by omega) hend
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, xAt_zero] at hmy; omega
    · exact h
  have hmem : m ∈ crossSet w y := mem_crossSet.mpr ⟨hmlt, Or.inl ⟨hmy, hmy1⟩⟩
  have hafter : ∀ j, m < j → j ≤ w.length → y + 1 ≤ xAt w j := by
    by_contra hcon
    have hQ : ∃ j, m < j ∧ j ≤ w.length ∧ xAt w j < y + 1 := by
      by_contra hno
      exact hcon fun j h1 h2 => by
        by_contra hc
        exact hno ⟨j, h1, h2, by omega⟩
    obtain ⟨hk1, hk2, hk3⟩ : m < Nat.find hQ ∧ Nat.find hQ ≤ w.length ∧
        xAt w (Nat.find hQ) < y + 1 := Nat.find_spec hQ
    set k := Nat.find hQ with hkdef
    have hkne : k ≠ m + 1 := by intro h; rw [h] at hk3; omega
    have hkgt : m + 1 < k := by omega
    have hkprev : ¬ (m < k - 1 ∧ k - 1 ≤ w.length ∧ xAt w (k - 1) < y + 1) :=
      Nat.find_min hQ (by omega)
    have hkprevhigh : y + 1 ≤ xAt w (k - 1) := by
      by_contra hc
      exact hkprev ⟨by omega, by omega, by omega⟩
    have hk1' : k - 1 + 1 = k := by omega
    have hstepk := xAt_succ_bounds w (k - 1) (by omega)
    rw [hk1'] at hstepk
    have hkmem : (k - 1) ∈ crossSet w y := by
      rw [mem_crossSet]
      refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
      rw [hk1']; omega
    have := hone _ hmem _ hkmem
    omega
  exact ⟨m, hm0, hmlt, hmy, hmy1, hlow, hafter⟩

/-! ## Part 4 — assembly -/

theorem path_eq_cons (w : List Step) : path w = ((0 : ℤ), (0 : ℤ)) :: (path w).tail := by
  cases w with
  | nil => rfl
  | cons s l => simp [path_def, List.scanl_cons]

theorem isSAW_of_tail {w : List Step} (h1 : ((path w).tail).Nodup)
    (h2 : ((0 : ℤ), (0 : ℤ)) ∉ (path w).tail) : IsSAW w := by
  unfold IsSAW
  rw [path_eq_cons w]
  exact List.nodup_cons.mpr ⟨h2, h1⟩

theorem nodup_path_tail_drop {w : List Step} (h : IsSAW w) (m : ℕ) :
    ((path (w.drop m)).tail).Nodup := by
  have h1 : (path w).tail.Nodup := List.Nodup.sublist (List.tail_sublist _) h
  rw [path_tail_split w m] at h1
  exact List.Nodup.of_map _ (List.nodup_append.mp h1).2.1

/-! ### Vertices of the prefix and of the suffix, indexed -/

theorem mem_path_tail_take_of {w : List Step} {m j : ℕ} (hj0 : 0 < j) (hjm : j ≤ m)
    (hjw : j ≤ w.length) : endPt (w.take j) ∈ (path (w.take m)).tail := by
  refine mem_path_tail_iff.mpr ⟨j, hj0, ?_, ?_⟩
  · rw [List.length_take]; omega
  · congr 1
    rw [List.take_take]
    congr 1
    omega

theorem mem_path_tail_take_x {w : List Step} {m : ℕ} {r : ℤ × ℤ}
    (h : r ∈ (path (w.take m)).tail) :
    ∃ j, 0 < j ∧ j ≤ m ∧ j ≤ w.length ∧ r.1 = xAt w j := by
  obtain ⟨j, hj0, hjm, rfl⟩ := mem_path_tail_iff.mp h
  rw [List.length_take] at hjm
  refine ⟨j, hj0, by omega, by omega, ?_⟩
  rw [← endX_eq_endPt, List.take_take, show min j m = j from by omega]
  rfl

theorem mem_path_tail_drop_of {w : List Step} {m j : ℕ} (hjm : m < j) (hjw : j ≤ w.length) :
    endPt ((w.drop m).take (j - m)) ∈ (path (w.drop m)).tail := by
  refine mem_path_tail_iff.mpr ⟨j - m, by omega, ?_, rfl⟩
  rw [List.length_drop]; omega

theorem x_mem_path_tail_drop_of {w : List Step} {m j : ℕ} (hjm : m < j) (_hjw : j ≤ w.length) :
    (endPt ((w.drop m).take (j - m))).1 = xAt w j - xAt w m := by
  rw [← endX_eq_endPt, endX_drop_take]
  congr 2
  omega

theorem mem_path_tail_drop_x {w : List Step} {m : ℕ} {r : ℤ × ℤ}
    (h : r ∈ (path (w.drop m)).tail) :
    ∃ j, m < j ∧ j ≤ w.length ∧ r.1 = xAt w j - xAt w m := by
  obtain ⟨k, hk0, hkm, rfl⟩ := mem_path_tail_iff.mp h
  rw [List.length_drop] at hkm
  refine ⟨m + k, by omega, by omega, ?_⟩
  rw [← endX_eq_endPt, endX_drop_take]

/-! ### The two directions -/

/-- **(⇐)** A single crossing of an interior level splits the bridge in two. -/
theorem isCut_of_singleCut {w : List Step} (hw : IsBridge w) {y : ℤ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ endX w - 1) (hcr : crossings w y = 1) :
    ∃ m, IsCut w m := by
  obtain ⟨m, hm0, hmlt, hmy, _, hlow, hhigh⟩ := exists_separator hy1 (by omega) hcr
  refine ⟨m, hm0, hmlt, ?_, ?_⟩
  · -- the prefix is a bridge: positivity is inherited, the upper bound is the low half
    have hpq : IsBridge (w.take m ++ w.drop m) := by rw [List.take_append_drop]; exact hw
    refine isBridge_of_append_left hpq ?_ ?_
    · intro h
      have hl := congrArg List.length h
      rw [List.length_take] at hl
      simp only [List.length_nil] at hl
      omega
    · intro r hr
      obtain ⟨j, _, hjm, _, hrx⟩ := mem_path_tail_take_x hr
      have : endX (w.take m) = xAt w m := rfl
      rw [this, hmy, hrx]
      exact hlow j hjm
  · -- the suffix is a bridge: the upper bound is free, positivity is the high half
    have hdrop_ne : w.drop m ≠ [] := by
      rw [Ne, List.drop_eq_nil_iff]; omega
    have hpos : ∀ r ∈ (path (w.drop m)).tail, 0 < r.1 := by
      intro r hr
      obtain ⟨j, hjm, hjw, hrx⟩ := mem_path_tail_drop_x hr
      have := hhigh j hjm hjw
      rw [hrx, hmy]
      omega
    refine ⟨hdrop_ne, ?_, fun p hp => ⟨hpos p hp, drop_upper hw m p hp⟩⟩
    refine isSAW_of_tail (nodup_path_tail_drop hw.2.1 m) ?_
    intro hmem
    have := hpos _ hmem
    simp at this

/-- **(⇒)** At a genuine split, the level through the junction is crossed exactly once. -/
theorem singleCut_of_isCut {w : List Step} {m : ℕ} (hcut : IsCut w m) :
    HasInteriorSingleCut w := by
  obtain ⟨hm0, hmlt, hbt, hbd⟩ := hcut
  have hsplit : endX w = xAt w m + endX (w.drop m) := endX_split w m
  have hy1 : 1 ≤ xAt w m := by have := endX_pos hbt; unfold xAt; omega
  have hdpos : 0 < endX (w.drop m) := endX_pos hbd
  have hlow : ∀ j, j ≤ m → xAt w j ≤ xAt w m := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [xAt_zero]; omega
    · have hjw : j ≤ w.length := by omega
      have h1 := (hbt.2.2 _ (mem_path_tail_take_of hj0 hj hjw)).2
      rw [← endX_eq_endPt] at h1
      exact h1
  have hhigh : ∀ j, m < j → j ≤ w.length → xAt w m + 1 ≤ xAt w j := by
    intro j hjm hjw
    have h1 := (hbd.2.2 _ (mem_path_tail_drop_of hjm hjw)).1
    rw [x_mem_path_tail_drop_of hjm hjw] at h1
    omega
  refine ⟨xAt w m, hy1, by omega, ?_⟩
  have hset : crossSet w (xAt w m) = {m} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · rw [mem_crossSet]
      refine ⟨hmlt, Or.inl ⟨rfl, ?_⟩⟩
      have h1 := hhigh (m + 1) (by omega) (by omega)
      have h2 := (xAt_succ_bounds w m hmlt).2
      omega
    · intro i hi
      rw [mem_crossSet] at hi
      obtain ⟨hilt, hcross⟩ := hi
      by_contra hne
      rcases Nat.lt_or_ge i m with h | h
      · have a1 := hlow i (by omega)
        have a2 := hlow (i + 1) (by omega)
        rcases hcross with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
      · have a1 := hhigh i (by omega) (by omega)
        have a2 := hhigh (i + 1) (by omega) (by omega)
        rcases hcross with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  rw [crossings, hset, Finset.card_singleton]

/-- **The Layer-4 characterisation.**  A bridge is *reducible* exactly when some interior
half-integer level `y + 1/2`, `1 ≤ y ≤ endX w - 1`, is crossed by exactly one edge.

This is the statement the direct-irreducible sweep is built on: if the transfer matrix
forbids single-edge boundary states at interior column cuts, it enumerates *irreducible*
bridges directly, with no renewal subtraction. -/
theorem reducible_iff_interiorSingleCut {w : List Step} (hw : IsBridge w) :
    ¬ IsIrredBridge w ↔ hasInteriorSingleCut w = true := by
  rw [hasInteriorSingleCut_iff]
  constructor
  · intro h
    have hnb : ∃ i, IsCut w i := by
      by_contra hno
      exact h (isIrredBridge_iff.mpr ⟨hw, fun i hi => hno ⟨i, hi⟩⟩)
    obtain ⟨i, hi⟩ := hnb
    exact singleCut_of_isCut hi
  · rintro ⟨y, hy1, hy2, hcr⟩ hirr
    obtain ⟨m, hm⟩ := isCut_of_singleCut hw hy1 hy2 hcr
    exact not_isCut_of_irred hirr m hm

/-! ## Part 5 — agreement with the exhaustively machine-checked definition -/

/-- `CutCheck.lean`'s definition, transcribed verbatim: the number of *edges* of `w`,
read off the zipped vertex list, that cross the level `y + 1/2`. -/
def crossingsZip (w : List Step) (y : ℤ) : ℕ :=
  ((path w).zip (path w).tail).countP
    (fun pq => (pq.1.1 == y && pq.2.1 == y + 1) || (pq.1.1 == y + 1 && pq.2.1 == y))

/-- `CutCheck.lean`'s `hasInteriorSingleCut`, transcribed verbatim. -/
def hasInteriorSingleCutZip (w : List Step) : Bool :=
  (List.range (endX w - 1).toNat).any (fun k => crossingsZip w ((k : ℤ) + 1) == 1)

theorem crossings_eq_countP (w : List Step) (y : ℤ) :
    crossings w y = (List.range w.length).countP (fun i => decide (CrossesAt w y i)) := by
  rw [List.countP_eq_length_filter]
  rfl

theorem zip_path_tail (w : List Step) :
    (path w).zip (path w).tail
      = (List.range w.length).map (fun i => (endPt (w.take i), endPt (w.take (i + 1)))) := by
  refine List.ext_getElem ?_ ?_
  · simp [path_length]
  · intro i h1 h2
    have hi : i < w.length := by simpa using h2
    have hp1 : i < (path w).length := by rw [path_length]; omega
    have hp2 : i + 1 < (path w).length := by rw [path_length]; omega
    simp only [List.getElem_zip, List.getElem_tail, List.getElem_map, List.getElem_range]
    rw [getElem_path w i hp1, getElem_path w (i + 1) hp2]

theorem crossingsZip_eq (w : List Step) (y : ℤ) : crossingsZip w y = crossings w y := by
  rw [crossingsZip, zip_path_tail, List.countP_map, crossings_eq_countP]
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp, CrossesAt, xAt, endX_eq_endPt]

theorem hasInteriorSingleCutZip_eq (w : List Step) :
    hasInteriorSingleCutZip w = hasInteriorSingleCut w := by
  unfold hasInteriorSingleCutZip hasInteriorSingleCut
  simp only [crossingsZip_eq]

/-- The characterisation, stated for the definition that `CutCheck.lean` verified
exhaustively for every walk of length 1..11. -/
theorem reducible_iff_interiorSingleCutZip {w : List Step} (hw : IsBridge w) :
    ¬ IsIrredBridge w ↔ hasInteriorSingleCutZip w = true := by
  rw [hasInteriorSingleCutZip_eq]
  exact reducible_iff_interiorSingleCut hw

/-- The rule the direct-irreducible sweep must implement, in positive form: a bridge is
irreducible exactly when **no** interior level is crossed exactly once. -/
theorem isIrredBridge_iff_no_interiorSingleCut {w : List Step} (hw : IsBridge w) :
    IsIrredBridge w ↔ hasInteriorSingleCut w = false := by
  have h := reducible_iff_interiorSingleCut hw
  constructor
  · intro hi
    rcases Bool.eq_false_or_eq_true (hasInteriorSingleCut w) with hb | hb
    · exact absurd hi (h.mpr hb)
    · exact hb
  · intro hb
    by_contra hi
    rw [h.mp hi] at hb
    exact Bool.noConfusion hb

/-- **The per-column filter form.**  For a bridge, irreducibility is the purely *local*
condition that every interior level is crossed at least twice.

This is the form campaign item E's `x`-sweep uses (`TUBES_PILOT.md` §8): sweeping along `x`
turns irreducibility into a per-column filter instead of the renewal recursion, which is
what removes the subtraction — and with it the two-sided intervals, the `×1.66`-per-span
amplification and the `A_lo/A_hi` direction trap.  Item E's filter is stated as `C_k ≥ 3`;
the gap between `≥ 2` here and `≥ 3` there is the parity of the crossing count, which is
proved below (`crossings_odd`), giving `isIrredBridge_iff_three_le_crossings` in item E's
exact form. -/
theorem isIrredBridge_iff_two_le_crossings {w : List Step} (hw : IsBridge w) :
    IsIrredBridge w ↔ ∀ y : ℤ, 1 ≤ y → y ≤ endX w - 1 → 2 ≤ crossings w y := by
  have hb : hasInteriorSingleCut w = false ↔ ¬ HasInteriorSingleCut w := by
    rw [← hasInteriorSingleCut_iff]
    cases hasInteriorSingleCut w <;> simp
  rw [isIrredBridge_iff_no_interiorSingleCut hw, hb]
  constructor
  · intro h y hy1 hy2
    have h1 : 1 ≤ crossings w y := one_le_crossings (by omega) (by omega)
    rcases Nat.lt_or_ge (crossings w y) 2 with hc | hc
    · exact absurd ⟨y, hy1, hy2, by omega⟩ h
    · exact hc
  · rintro h ⟨y, hy1, hy2, hc⟩
    have := h y hy1 hy2
    omega

/-! ## Part 6 — parity of the crossing count -/

/-- Edges crossing `y + 1/2` upwards. -/
def upSet (w : List Step) (y : ℤ) : Finset ℕ :=
  (Finset.range w.length).filter (fun i => xAt w i = y ∧ xAt w (i + 1) = y + 1)

/-- Edges crossing `y + 1/2` downwards. -/
def downSet (w : List Step) (y : ℤ) : Finset ℕ :=
  (Finset.range w.length).filter (fun i => xAt w i = y + 1 ∧ xAt w (i + 1) = y)

theorem crossSet_eq_union (w : List Step) (y : ℤ) :
    crossSet w y = upSet w y ∪ downSet w y := by
  ext i
  simp only [mem_crossSet, upSet, downSet, Finset.mem_union, Finset.mem_filter,
    Finset.mem_range, CrossesAt]
  tauto

theorem disjoint_up_down (w : List Step) (y : ℤ) : Disjoint (upSet w y) (downSet w y) := by
  rw [Finset.disjoint_left]
  intro i hu hd
  simp only [upSet, downSet, Finset.mem_filter] at hu hd
  omega

theorem crossings_eq_up_add_down (w : List Step) (y : ℤ) :
    crossings w y = (upSet w y).card + (downSet w y).card := by
  rw [crossings, crossSet_eq_union, Finset.card_union_of_disjoint (disjoint_up_down w y)]

/-- `1` while the walk is above the level `y + 1/2`, `0` below. -/
def hiInd (w : List Step) (y : ℤ) (j : ℕ) : ℤ := if y + 1 ≤ xAt w j then 1 else 0

theorem hiInd_diff (w : List Step) (y : ℤ) (i : ℕ) (hi : i < w.length) :
    hiInd w y (i + 1) - hiInd w y i
      = (if xAt w i = y ∧ xAt w (i + 1) = y + 1 then (1 : ℤ) else 0)
        - (if xAt w i = y + 1 ∧ xAt w (i + 1) = y then (1 : ℤ) else 0) := by
  have hstep := xAt_succ_bounds w i hi
  unfold hiInd
  split_ifs <;> omega

theorem card_filter_cast (w : List Step) (P : ℕ → Prop) [DecidablePred P] :
    (((Finset.range w.length).filter P).card : ℤ)
      = ∑ i ∈ Finset.range w.length, (if P i then (1 : ℤ) else 0) := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- **Up-crossings exceed down-crossings by exactly one** at an interior level: the walk
starts below it and ends above it, and each step moves `x` by at most `1`. -/
theorem up_sub_down (w : List Step) (y : ℤ) (hy0 : 0 ≤ y) (hend : y + 1 ≤ endX w) :
    ((upSet w y).card : ℤ) - ((downSet w y).card : ℤ) = 1 := by
  have key : ∑ i ∈ Finset.range w.length, (hiInd w y (i + 1) - hiInd w y i)
      = hiInd w y w.length - hiInd w y 0 := Finset.sum_range_sub _ _
  have hlast : hiInd w y w.length = 1 := by
    have hh : y + 1 ≤ xAt w w.length := by rw [xAt_length]; exact hend
    unfold hiInd
    exact if_pos hh
  have hfirst : hiInd w y 0 = 0 := by
    have hh : ¬ (y + 1 ≤ xAt w 0) := by rw [xAt_zero]; omega
    unfold hiInd
    exact if_neg hh
  rw [hlast, hfirst] at key
  have hsplit : ∑ i ∈ Finset.range w.length, (hiInd w y (i + 1) - hiInd w y i)
      = (∑ i ∈ Finset.range w.length,
          (if xAt w i = y ∧ xAt w (i + 1) = y + 1 then (1 : ℤ) else 0))
        - (∑ i ∈ Finset.range w.length,
          (if xAt w i = y + 1 ∧ xAt w (i + 1) = y then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi =>
      hiInd_diff w y i (Finset.mem_range.mp hi)
  rw [hsplit] at key
  rw [upSet, downSet, card_filter_cast, card_filter_cast]
  omega

/-- **The crossing count at an interior level is odd.** -/
theorem crossings_odd (w : List Step) (y : ℤ) (hy0 : 0 ≤ y) (hend : y + 1 ≤ endX w) :
    crossings w y = 2 * (downSet w y).card + 1 := by
  have h := up_sub_down w y hy0 hend
  have h2 : (upSet w y).card = (downSet w y).card + 1 := by omega
  rw [crossings_eq_up_add_down, h2]
  omega

/-- At an interior level the crossing count is `1` or at least `3` — never `2`. -/
theorem three_le_crossings_of_ne_one {w : List Step} {y : ℤ} (hy0 : 0 ≤ y)
    (hend : y + 1 ≤ endX w) (h : crossings w y ≠ 1) : 3 ≤ crossings w y := by
  have hodd := crossings_odd w y hy0 hend
  omega

/-- **The per-column filter, in item E's exact form.**  For a bridge, irreducibility is the
local condition `C_k ≥ 3` at every interior column cut — which is what `TUBES_PILOT.md` §8
states the `x`-sweep uses.  The step from `≥ 2` to `≥ 3` is `crossings_odd`. -/
theorem isIrredBridge_iff_three_le_crossings {w : List Step} (hw : IsBridge w) :
    IsIrredBridge w ↔ ∀ y : ℤ, 1 ≤ y → y ≤ endX w - 1 → 3 ≤ crossings w y := by
  rw [isIrredBridge_iff_two_le_crossings hw]
  constructor
  · intro h y hy1 hy2
    exact three_le_crossings_of_ne_one (by omega) (by omega) (by have := h y hy1 hy2; omega)
  · intro h y hy1 hy2
    have := h y hy1 hy2
    omega


end SawBound
