import LeanProofs.UnevenGraph.Boxes

/-! # The arithmetic of the bound

`g n t = t (n-t) (n-1-t)^3` is half the score of the complete split graph. `bd a b Y` is `a` times the upper
bound for half the score of a threshold word with `a` zeros and `b` ones, without the correction term. -/

namespace UnevenGraph

/-- Half the score of the split graph with `t` dominating vertices. -/
def g {R : Type*} [CommRing R] (n t : R) : R := t*(n-t)*(n-1-t)^3

/-- One step to the right of `k` decreases `g`. Here `m = n-1-t`. -/
lemma step_down {t m : ℤ} (ht : 1 ≤ t) (hm : 1 ≤ m) (h : m ≤ 4*t+2) : g (m+1+t) (t+1) < g (m+1+t) t := by
  have e : g (m+1+t) t - g (m+1+t) (t+1) = m*(t*(4*m^2-3*m+1)-(m-1)^3) := by unfold g; ring
  have : 0 < t*(4*m^2-3*m+1)-(m-1)^3 := by
    rcases le_or_gt m 4 with h4 | h4
    · interval_cases m <;> nlinarith
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 4*t+2-m) (by nlinarith : 0 ≤ 4*m^2-3*m+1)]
  nlinarith [mul_pos (by linarith : 0 < m) this]

/-- One step up to `k` increases `g`. -/
lemma step_up {t m : ℤ} (ht : 0 ≤ t) (h : 4*t+3 ≤ m) : g (m+1+t) t < g (m+1+t) (t+1) := by
  have e : g (m+1+t) (t+1) - g (m+1+t) t = m*((m-1)^3-t*(4*m^2-3*m+1)) := by unfold g; ring
  have : 0 < (m-1)^3-t*(4*m^2-3*m+1) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ m-3-4*t) (by nlinarith : 0 ≤ 4*m^2-3*m+1)]
  nlinarith [mul_pos (by linarith : 0 < m) this]

lemma right_of {n k : ℤ} (hk : 1 ≤ k) (h : n ≤ 5*k+3) (j : ℕ) (hj : k + (j+1) ≤ n-1) :
    g n (k+(j+1)) < g n k := by
  induction j with
  | zero =>
    have := step_down (t := k) (m := n-1-k) hk (by push_cast at hj; linarith) (by linarith)
    rw [show n-1-k+1+k = n by ring] at this
    simpa using this
  | succ j ih =>
    push_cast at hj ⊢
    have h1 := ih (by linarith)
    have := step_down (t := k+(j+1)) (m := n-1-(k+(j+1))) (by linarith) (by linarith) (by linarith)
    rw [show n-1-(k+((j:ℤ)+1))+1+(k+(j+1)) = n by ring] at this
    rw [show k+((j:ℤ)+1+1) = k+(j+1)+1 by ring]
    exact this.trans h1

lemma left_of {n k : ℤ} (h : 5*k-1 ≤ n) (j : ℕ) (hj : 0 ≤ k - (j+1)) :
    g n (k-(j+1)) < g n k := by
  induction j with
  | zero =>
    have := step_up (t := k-1) (m := n-1-(k-1)) (by push_cast at hj; linarith) (by linarith)
    rw [show n-1-(k-1)+1+(k-1) = n by ring, show k-1+1 = k by ring] at this
    simpa using this
  | succ j ih =>
    push_cast at hj ⊢
    have h1 := ih (by linarith)
    have := step_up (t := k-(j+1+1)) (m := n-1-(k-(j+1+1))) (by linarith) (by linarith)
    rw [show n-1-(k-((j:ℤ)+1+1))+1+(k-(j+1+1)) = n by ring, show k-((j:ℤ)+1+1)+1 = k-(j+1) by ring] at this
    exact this.trans h1

/-- `k = ⌊(n+1)/5⌋` is the unique maximiser of `g n` on `0, ..., n-1`. -/
lemma g_lt {n k t : ℕ} (hn : 4 ≤ n) (hk : k = (n+1)/5) (ht : t ≤ n-1) (hne : t ≠ k) :
    g (n:ℤ) t < g (n:ℤ) k := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = t+(j+1) := ⟨k-t-1, by omega⟩
    have := left_of (n := n) (k := ((t+(j+1) : ℕ) : ℤ)) (by omega) j (by omega)
    rwa [show ((t+(j+1) : ℕ) : ℤ) - (j+1) = t by push_cast; ring] at this
  · obtain ⟨j, rfl⟩ : ∃ j, t = k+(j+1) := ⟨t-k-1, by omega⟩
    have := right_of (n := n) (k := k) (by omega) (by omega) j (by omega)
    exact_mod_cast this

/-- The first weight `A = n a + 3Y - X`, where `X = a b - Y`. -/
def wA {R : Type*} [CommRing R] (a b Y : R) : R := (a+b+1)*a+3*Y-(a*b-Y)
/-- The second weight `B = n b + 3X - Y`. -/
def wB {R : Type*} [CommRing R] (a b Y : R) : R := (a+b+1)*b+3*(a*b-Y)-Y
/-- `a U(Y/a)`. -/
def bd {R : Type*} [CommRing R] (a b Y : R) : R := wA a b Y*a^2*(a*b-Y)+wB a b Y*Y^2

/-- The check for one triple: strict inequality, or the split graph itself. -/
def okTriple (a b Y : ℕ) : Bool :=
  let c : ℤ := if Y ≤ a then (a*wA (a:ℤ) b Y-b*wB (a:ℤ) b Y)*(Y*(a-Y)) else 0
  let k := (a+b+2)/5
  decide (a*wA (a:ℤ) b Y < b*wB (a:ℤ) b Y) || decide (bd (a:ℤ) b Y - c < a*g ((a+b+1:ℕ):ℤ) k)
    || (decide (Y = 0) && decide (b = k))

/-- The table for `n ≤ 28`. -/
lemma small_table : ∀ s < 28, 3 ≤ s → ∀ b < s, 1 ≤ b → ∀ Y < (s-b)*b+1, okTriple (s-b) b Y = true := by
  decide +kernel

end UnevenGraph
