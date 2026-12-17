import PathDefs
namespace KN

/-- A prefix scan. Field hit records the last positive time the level was
visited, or zero if it was never reached at a positive time. -/
structure Stats where
  height : ℤ
  low : ℤ
  first : ℕ
  last : ℕ
  hit : ℕ
  steps : ℕ

def scan (L : ℕ) (w : Rows) (level : ℤ) : ℕ → Stats
  | 0 => ⟨0,0,0,0,0,0⟩
  | k+1 =>
    let s := scan L w level k
    let h := s.height + (w.1 (k%L) - w.2 k)
    ⟨h, min s.low h, if h < s.low then k+1 else s.first,
     if h ≤ s.low then k+1 else s.last, if h = level then k+1 else s.hit, s.steps+1⟩

def sourceIndex (L : ℕ) (w : Rows) := (scan L w 0 (2*L)).first - 1
def baseIndex (L : ℕ) (w : Rows) :=
  let s := scan L w 0 (2*L)
  let j := (scan L w (s.low + 1) (2*L)).hit
  if j - s.last ≤ L then s.last else j

theorem scan_cost (L : ℕ) (w : Rows) (z : ℤ) (k : ℕ) : (scan L w z k).steps = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan, ih]

theorem scan_height (L : ℕ) (w : Rows) (z : ℤ) (k : ℕ) : (scan L w z k).height = ht L w k := by
  induction k with
  | zero => simp [scan, ht, Rooted.H]
  | succ k ih => simp only [scan, ih, ht, Rooted.H, Finset.sum_range_succ]
end KN
