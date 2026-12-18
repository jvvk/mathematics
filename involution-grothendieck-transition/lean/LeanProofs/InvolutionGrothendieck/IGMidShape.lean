import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAscFree
import LeanProofs.InvolutionGrothendieck.IGInterior
import LeanProofs.InvolutionGrothendieck.IGFlip

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem mid_shape {n N : ℕ} {y : Inv} {j k d : ℕ}
    (hA : Admissible n N y j k) (hM : ∀ e, UA n y e → j < e ∧ e + 1 < k)
    (hd : UA n y d) : Interior n j k y := by
  obtain ⟨hnN, hy, hfix, hj1, hjk, hkn, hev⟩ := hA
  have hdd := hM d hd
  have hmk : ev y k = j := Adm_mark_inv ⟨hnN, hy, hfix, hj1, hjk, hkn, hev⟩
  have step : ∀ m, k ≤ m → m + 1 ≤ n → ev y m ≤ j → ev y (m + 1) < ev y m := by
    intro m hm hmn hmj
    by_contra hc
    push_neg at hc
    have hne : ev y m ≠ ev y (m + 1) := by
      intro h
      have := Adm_inj ⟨hnN, hy, hfix, hj1, hjk, hkn, hev⟩ (by omega) (by omega)
        (by omega) (by omega) h
      omega
    have hlt : ev y m < ev y (m + 1) := lt_of_le_of_ne hc hne
    have hno : ¬ UA n y m := fun hu => by have := hM m hu; omega
    have := asc_fixed (by omega) (by omega) hno hlt
    omega
  have dec : ∀ m, k ≤ m → m ≤ n → ev y m ≤ j := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact hmk.le
    | succ m hm ih =>
      intro hmn
      have h1 := ih (by omega)
      have := step m hm hmn h1
      omega
  refine ⟨?_, ?_⟩
  · intro i hi1 hij
    have := ascfree_adm (j := j) (k := k) (L := i) (R := j)
      ⟨hnN, hy, hfix, hj1, hjk, hkn, hev⟩ (by omega) hi1 hij
      (by rw [hev]; omega)
      (fun e h1 h2 hu => by have := hM e hu; omega)
    rcases this with h | h
    · rw [hev] at h; exact h
    · have := h j (by omega) le_rfl
      omega
  · intro l hl hln
    have h1 := step (l - 1) (by omega) (by omega) (dec (l - 1) (by omega) (by omega))
    have h2 := dec (l - 1) (by omega) (by omega)
    have e : l - 1 + 1 = l := by omega
    rw [e] at h1
    omega

theorem mid_shape_theta {n N : ℕ} {y : Inv} {j k d : ℕ}
    (hA : Admissible n N y j k) (hM : ∀ e, UA n y e → j < e ∧ e + 1 < k)
    (hd : UA n y d) : Interior n j k (theta N d y) := by
  have hI := mid_shape hA hM hd
  have hdd := hM d hd
  have hdn : d < n := hd.2.1
  have ht : theta N d y = susL N d y :=
    theta_eq_susL_of_UA hA.2.1 hA.1 hd
  have hsv : ∀ x, x ≠ d → x ≠ d + 1 → sv d x = x := by
    intro x h1 h2
    unfold sv
    split_ifs <;> omega
  have hnN := hA.1
  refine ⟨?_, ?_⟩
  · intro i hi1 hij
    have h := hI.1 i hi1 hij
    rw [ht, ev_susL (by omega) (by omega), hsv i (by omega) (by omega),
      hsv _ (by omega) (by omega)]
    exact h
  · intro l hl hln
    have h := hI.2 l hl hln
    rw [ht, ev_susL (by omega) (by omega), hsv l (by omega) (by omega),
      hsv _ (by omega) (by omega)]
    exact h

#print axioms mid_shape
#print axioms mid_shape_theta

end IG
