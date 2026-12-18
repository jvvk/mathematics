import Mathlib

/-!
# Runs of undrawn interior edges

Write the interior vertical edges `v_1, …, v_{n-1}` as a list of booleans, `true` when the edge is
undrawn. A run of `a` consecutive attackable boxes is exactly a run of `a + 1` consecutive undrawn
interior edges, so the paper's `∑_s ⌈a_s/2⌉` (Section 4) is `∑ ⌊m/2⌋` over the maximal runs of
`true` of length `m`, which is the number of `true` entries whose rank in their run is even.

`runPairs c l` counts these entries scanning left to right; the flag `c` says whether the entry
before has odd rank. `rankEven c l i` is the flag on reaching entry `i`, so an undrawn edge at `i`
has even rank exactly when `rankEven false l i = true`. Lemma 5 of the paper (cutting a run) is
`runPairs_set_le` (drawing an interior edge never increases the sum) and `runPairs_set_lt`
(drawing an edge of even rank lowers it by one). In the paper's language: drawing the edge between
`r_i` and `r_{i+1}` in a run `r_1, …, r_a` of attackable boxes removes the undrawn edge of rank
`i + 1`, which lowers the sum when `i` is odd.
-/

namespace MisereDotsBoxes

/-- Number of `true` entries of even rank within their run
(`c`: the previous entry has odd rank). -/
def runPairs : Bool → List Bool → ℕ
  | _, [] => 0
  | c, x :: t => (if x && c then 1 else 0) + runPairs (if x then !c else false) t

/-- The flag of `runPairs` on reaching entry `i`. -/
def rankEven : Bool → List Bool → ℕ → Bool
  | c, [], _ => c
  | c, _ :: _, 0 => c
  | c, x :: t, i + 1 => rankEven (if x then !c else false) t i

@[simp] lemma runPairs_nil (c : Bool) : runPairs c [] = 0 := rfl

@[simp] lemma runPairs_cons (c x : Bool) (t : List Bool) :
    runPairs c (x :: t) = (if x && c then 1 else 0) + runPairs (if x then !c else false) t := rfl

lemma runPairs_false_le_true (l : List Bool) :
    runPairs false l ≤ runPairs true l ∧ runPairs true l ≤ runPairs false l + 1 := by
  induction l with
  | nil => simp
  | cons x t ih => cases x <;> simp; omega

/-- Drawing an interior edge never increases the count (Lemma 5, last sentence). -/
lemma runPairs_set_le (l : List Bool) (c : Bool) (i : ℕ) :
    runPairs c (l.set i false) ≤ runPairs c l := by
  induction l generalizing c i with
  | nil => simp
  | cons x t ih =>
    cases i with
    | zero =>
      have := runPairs_false_le_true t
      cases x <;> cases c <;> simp [this.1]
    | succ i =>
      simp only [List.set_cons_succ, runPairs_cons]
      have := ih (if x then !c else false) i
      omega

/-- Drawing an undrawn edge of even rank lowers the count by at least one (Lemma 5). -/
lemma runPairs_set_lt (l : List Bool) (c : Bool) (i : ℕ) (hi : l[i]? = some true)
    (he : rankEven c l i = true) : runPairs c (l.set i false) + 1 ≤ runPairs c l := by
  induction l generalizing c i with
  | nil => simp at hi
  | cons x t ih =>
    cases i with
    | zero =>
      simp at hi; subst hi
      simp [rankEven] at he; subst he
      simp
    | succ i =>
      simp only [List.set_cons_succ, runPairs_cons]
      simp only [List.getElem?_cons_succ] at hi
      have := ih (if x then !c else false) i hi he
      omega

lemma rankEven_zero (c : Bool) (l : List Bool) : rankEven c l 0 = c := by
  cases l <;> rfl

/-- The flag after an entry: it flips after an undrawn edge and resets after a drawn one. -/
lemma rankEven_succ (l : List Bool) (c : Bool) (i : ℕ) (x : Bool) (hi : l[i]? = some x) :
    rankEven c l (i + 1) = if x then !rankEven c l i else false := by
  induction l generalizing c i with
  | nil => simp at hi
  | cons y t ih =>
    cases i with
    | zero =>
      simp at hi; subst hi
      cases t <;> simp [rankEven]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simpa [rankEven] using ih (if y then !c else false) i hi

lemma runPairs_replicate (m : ℕ) :
    runPairs false (List.replicate m true) = m / 2 ∧
      runPairs true (List.replicate m true) = (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, runPairs_cons]
    simp [ih]
    omega

/-- A positive count needs two adjacent undrawn edges
(or an odd-rank entry just before the list). -/
lemma runPairs_pos (l : List Bool) (c : Bool) (h : 0 < runPairs c l) :
    (c = true ∧ l[0]? = some true) ∨ ∃ i, l[i]? = some true ∧ l[i + 1]? = some true := by
  induction l generalizing c with
  | nil => simp at h
  | cons x t ih =>
    by_cases hx : x = true ∧ c = true
    · left; obtain ⟨rfl, rfl⟩ := hx; simp
    · have h' : 0 < runPairs (if x then !c else false) t := by
        cases x <;> cases c <;> simp_all
      rcases ih _ h' with ⟨hc, ht⟩ | ⟨i, hi⟩
      · right; refine ⟨0, ?_, ?_⟩
        · cases x <;> simp_all
        · simpa using ht
      · right; exact ⟨i + 1, by simpa using hi.1, by simpa using hi.2⟩

end MisereDotsBoxes
