import PathDefs
import ScanHit
import Distance
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem scan_base {L x y : ℕ} {w : Rows} (hL : 0 < L) (hw : Pair L x y w) (hN : ht L w (2*L) = 2) :
    eligible L w (baseIndex L w) ∧ ¬ extra L w (baseIndex L w) := by
  have h := scan_both hL hw hN
  try dsimp only at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [baseIndex]
  generalize (scan L w 0 (2*L)).last = i at h1 h2 h3 ⊢
  generalize (scan L w ((scan L w 0 (2*L)).low+1) (2*L)).hit = j at h1 h2 h3 ⊢
  have hj2 : j < 2*L := h3.1
  split_ifs with hc
  · have e : (i+(j-i))%(2*L) = j := by
      rw [show i+(j-i) = j by omega]; exact Nat.mod_eq_of_lt hj2
    have hd := distance (j := j-i) hL hw hN h2 (by rw [e]; exact h3) (by omega) (by omega)
    refine ⟨hd.1.2 hc, ?_⟩
    rintro ⟨h4, h5⟩
    have := (hd.2 hc).1 h5
    omega
  · have e : (j+(2*L-(j-i)))%(2*L) = i := by
      rw [show j+(2*L-(j-i)) = i+2*L by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hd := distance (j := 2*L-(j-i)) hL hw hN h3 (by rw [e]; exact h2) (by omega) (by omega)
    refine ⟨hd.1.2 (by omega), ?_⟩
    rintro ⟨h4, h5⟩
    have := (hd.2 (by omega)).1 h5
    omega

end KN
