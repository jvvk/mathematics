import SlowBound
open MeasureTheory Set
noncomputable section
namespace Corner.Duration
lemma exc_separate {X : ℤ → ℤ} {a c r s H : ℤ} (e : Exc X a c H) (f : Exc X r s H)
    (t : a < r) : c ≤ r := by
  by_contra! k
  have l := (e.2.2.1 r t k).1
  have u : s < c := by
    rcases lt_trichotomy s c with v|v|v
    · exact v
    · have := e.2.1
      have y := f.2.1
      rw [v] at y; omega
    · have := e.2.1
      have := (f.2.2.1 c k v).1; omega
  obtain ⟨j,p,q,g⟩ := f.2.2.2
  have := (e.2.2.1 j (by omega) (by omega)).2
  omega
lemma slow_unique {w : Pattern} {d H a r : ℤ} {b : Bool} {t : ℕ} (hh : 0 < H)
    (k : w ∈ slow b d H a t) (v : w ∈ slow b d H r t)
    (l : a ≤ r+t) (u : r ≤ a+t) : a=r := by
  obtain ⟨c,e⟩ := k.1
  obtain ⟨s,f⟩ := v.1
  have := slow_length hh k e
  have := slow_length hh v f
  rcases lt_trichotomy a r with p|p|p
  · have := exc_separate e f p; omega
  · exact p
  · have := exc_separate f e p; omega
def tall (n : ℕ) := 16*n
def spanTime (n : ℕ) := 4*n^2
def places (n : ℕ) := Fin (n^2) × Fin (n^2)
def startAt {n : ℕ} (z : Fin (n^2) × Fin (n^2)) (b : Bool) : ℤ :=
  if b then 2*(z.1.val:ℤ) else 2*(z.2.val:ℤ)
def selected (n : ℕ) (z : Fin (n^2) × Fin (n^2)) :=
  slow true 1 (tall n) (startAt z true) (spanTime n) ∩
  slow false 1 (tall n) (startAt z false) (spanTime n)
lemma start_range {n : ℕ} (z : Fin (n^2) × Fin (n^2)) (b : Bool) :
    0 ≤ startAt z b ∧ startAt z b ≤ spanTime n := by
  unfold startAt spanTime; split <;> omega
lemma start_even {n : ℕ} (z : Fin (n^2) × Fin (n^2)) (b : Bool) : (startAt z b)%2=0 := by
  unfold startAt; split <;> omega
lemma compatible_start {n : ℕ} (z : Fin (n^2) × Fin (n^2)) :
    compatible 1 (startAt z) (tall n) := by
  have := start_even z true; have := start_even z false
  simp only [compatible,tall,ite_true]; omega
lemma selected_meas (n : ℕ) (z : Fin (n^2) × Fin (n^2)) : MeasurableSet (selected n z) :=
  (slow_meas ..).inter (slow_meas ..)
theorem unique_selected {n : ℕ} (hn : 0 < n) {w : Pattern} {z y : Fin (n^2) × Fin (n^2)}
    (k : w ∈ selected n z) (v : w ∈ selected n y) : z=y := by
  have h : 0 < (tall n : ℤ) := by unfold tall; positivity
  have l (b : Bool) : startAt z b ≤ startAt y b+spanTime n := by
    have := start_range z b; have := start_range y b; omega
  have u (b : Bool) : startAt y b ≤ startAt z b+spanTime n := by
    have := start_range z b; have := start_range y b; omega
  have x := slow_unique h k.1 v.1 (l true) (u true)
  have y' := slow_unique h k.2 v.2 (l false) (u false)
  simp only [startAt,ite_true,Bool.false_eq_true,ite_false] at x y'
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
#print axioms unique_selected
end Corner.Duration

