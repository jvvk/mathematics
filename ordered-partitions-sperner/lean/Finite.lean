import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace OrderedCuts

def A (h : ℕ) := 3 * (104 * (h-1) / 29 + 2) - 5 * h
def B (h : ℕ) := 3 * A h + 4 * (h-1)
def S (h : ℕ) := 18 * A h * (h+1)
def bin (a d : ℕ) := Nat.factorial (a+d) / (Nat.factorial a * Nat.factorial d)
def top (h a b d : ℕ) := (bin (a+b) d - bin a d) * 6 * h * B h
def bot (h a b d : ℕ) := (A h * B h * bin a d + S h) * bin (a+b) d
def side (h a b d : ℕ) := (top h a b d * 100000) / bot h a b d + 1
def peak (h a b : ℕ) : ℕ :=
  ((List.range (h+1)).map (fun i => side h a b (i+1))).foldl max 0
def factor (h : ℕ) := h * (A h + 5) + (h + 1)*(A h+5+3*h)
def test (h : ℕ) := (List.range h).all fun i => (List.range (h-i)).all fun j =>
  decide ((peak h (i+1) (j+1) + peak h (j+1) (i+1)) * factor h < 100000 * h * (A h + 5))
set_option maxHeartbeats 0 in
theorem tests {h : ℕ} (l : 3 ≤ h) (u : h ≤ 24) : test h = true := by
  interval_cases h <;> decide +kernel

theorem le_fold (l : List ℕ) (n x : ℕ) (hx : x ∈ l ∨ x ≤ n) :
    x ≤ l.foldl max n := by
  induction l generalizing n with
  | nil => simpa using hx
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [List.mem_cons] at hx
    rcases hx with ((rfl | h) | h)
    · exact Or.inr (le_max_right _ _)
    · exact Or.inl h
    · exact Or.inr (h.trans (le_max_left _ _))

theorem side_le {h a b d : ℕ} (l : 1 ≤ d) (u : d ≤ h+1) :
    side h a b d ≤ peak h a b := by
  apply le_fold
  left
  apply List.mem_map.mpr
  exact ⟨d-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel l]⟩

theorem peak_test {h a b : ℕ} (l : 3 ≤ h) (u : h ≤ 24) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hs : a+b ≤ h+1) :
    (peak h a b + peak h b a) * factor h < 100000 * h * (A h + 5) := by
  have H := List.all_eq_true.mp (tests l u) (a-1) (List.mem_range.mpr (by omega))
  have K := List.all_eq_true.mp H (b-1) (List.mem_range.mpr (by omega))
  simpa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using K

#print axioms tests
end OrderedCuts
