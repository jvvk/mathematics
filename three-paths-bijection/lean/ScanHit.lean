import PathDefs
import ScanMin
import Heights
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem scan_hit (L : ℕ) (w : Rows) (z : ℤ) (k : ℕ) {j : ℕ} (hj : 0 < j) (hjk : j ≤ k) (hz : ht L w j = z) :
    let u := (scan L w z k).hit
    j ≤ u ∧ u ≤ k ∧ ht L w u = z ∧ ∀ i, u < i → i ≤ k → ht L w i ≠ z := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have hstep : (scan L w z (k+1)).hit
        = if ht L w (k+1) = z then k+1 else (scan L w z k).hit := by
      simp only [scan, scan_height, ht, Rooted.H, Finset.sum_range_succ]
    dsimp only
    rw [hstep]
    by_cases h : ht L w (k+1) = z
    · rw [ite_eq_left h]
      exact ⟨hjk, le_refl _, h, fun i h1 h2 => by exfalso; omega⟩
    · rw [ite_eq_right h]
      have hjk' : j ≤ k := by
        by_contra hc
        have : j = k+1 := by omega
        subst this
        exact h hz
      have key := ih hj hjk' hz
      dsimp only at key
      obtain ⟨a, b, c, d⟩ := key
      refine ⟨a, by omega, c, ?_⟩
      intro i h1 h2
      by_cases hi : i = k+1
      · subst hi
        exact h
      · exact d i h1 (by omega)

theorem scan_both {L x y : ℕ} {w : Rows} (hL : 0 < L) (hw : Pair L x y w) (hN : ht L w (2*L) = 2) :
    let s := scan L w 0 (2*L)
    let j := (scan L w (s.low+1) (2*L)).hit
    s.last < j ∧ pos L w s.last ∧ pos L w j := by
  dsimp only
  have hm := scan_min L w 0 (2*L)
  dsimp only at hm
  obtain ⟨hf, hl, hf2, hl2, hmin, hfirst, hlast⟩ := hm
  generalize scan L w 0 (2*L) = s at *
  have h0 : ht L w 0 = 0 := by simp [ht, Rooted.H]
  have hlow : s.low ≤ 0 := by
    have := hmin 0 (by omega)
    omega
  have hlt : s.last < 2*L := by
    by_contra hc
    have : s.last = 2*L := by omega
    rw [this] at hl2
    omega
  have hs := ht_steps hw s.last
  have h1 := hlast (s.last+1) (by omega) (by omega)
  have h2 : ht L w (s.last+1) = s.low+1 := by omega
  have key := scan_hit L w (s.low+1) (2*L) (j := s.last+1) (by omega) (by omega) h2
  dsimp only at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  generalize (scan L w (s.low+1) (2*L)).hit = u at *
  have hu : u < 2*L := by
    by_contra hc
    have : u = 2*L := by omega
    rw [this] at k3
    omega
  refine ⟨by omega, ?_, ?_⟩
  · unfold pos TwoStarts.Good
    refine ⟨hlt, fun t ha hb => ?_, fun t hc => ?_⟩
    · have := hlast t ha hb
      omega
    · have := hmin t (by omega)
      omega
  · unfold pos TwoStarts.Good
    refine ⟨hu, fun t ha hb => ?_, fun t hc => ?_⟩
    · have a := hlast t (by omega) hb
      have b := k4 t ha hb
      omega
    · have := hmin t (by omega)
      omega

end KN
