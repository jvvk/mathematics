import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTop
import LeanProofs.InvolutionGrothendieck.IGFixed

open IGF

set_option maxHeartbeats 8000000

namespace IG

lemma mem_cellsF_iff (a k p q : ℕ) :
    (p, q) ∈ cellsF a k ↔ q = a ∧ a ≤ p ∧ p ≤ a + k := by
  simp only [cellsF, Finset.mem_insert, Finset.mem_image, Finset.mem_Ioc, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h, ⟨h3, h4⟩, h5, h6⟩) <;> omega
  · rintro ⟨h1, h2, h3⟩
    by_cases hp : p = a
    · left; omega
    · right; exact ⟨p, ⟨by omega, h3⟩, rfl, by omega⟩

theorem fixed_terminal_diag {n N c t a r : ℕ} {y u : Inv}
    (hw : WForm n N c y) (ha : a = c + 1) (hat : a ≤ t) (htb : t ≤ n - c)
    (hr : r = if t = n - c then n + 1 else t + 1)
    (hu : u ∈ allInvs N)
    (hua : ev u a = r) (hur : ev u r = a)
    (huo : ∀ i, 1 ≤ i → i ≤ N → i ≠ a → i ≠ r → ev u i = ev y i) :
    Dominant N u ∧ Disjoint (cellsF a (t - a)) (invDiag N y) ∧
      invDiag N u = cellsF a (t - a) ∪ invDiag N y := by
  have hn := hw.2.1
  have h2c := hw.2.2.1
  have hr' : (t = n - c ∧ r = n + 1) ∨ (t < n - c ∧ r = t + 1) := by
    split_ifs at hr with h
    · left; exact ⟨h, hr⟩
    · right; exact ⟨by omega, hr⟩
  have evu : ∀ i, 1 ≤ i → i ≤ N → ev u i =
      if i = a then r else if i = r then a else
        if i ≤ n then (if i ≤ c ∨ n - c < i then n + 1 - i else i) else i := by
    intro i h1 h2
    have e := hw.2.2.2 i h1 h2
    by_cases ia : i = a
    · rw [if_pos ia, ia]; exact hua
    by_cases ir : i = r
    · rw [if_neg ia, if_pos ir, ir]; exact hur
    rw [if_neg ia, if_neg ir, ← e]
    exact huo i h1 h2 ia ir
  have key : ∀ i, 1 ≤ i → i ≤ N →
      (i = a ∧ ev u i = r) ∨
      (i = r ∧ i ≠ a ∧ ev u i = a) ∨
      (i ≠ a ∧ i ≠ r ∧ i ≤ n ∧ (i ≤ c ∨ n - c < i) ∧ ev u i = n + 1 - i) ∨
      (i ≠ a ∧ i ≠ r ∧ i ≤ n ∧ ¬ (i ≤ c ∨ n - c < i) ∧ ev u i = i) ∨
      (i ≠ a ∧ i ≠ r ∧ n < i ∧ ev u i = i) := by
    intro i h1 h2
    have e := evu i h1 h2
    by_cases ia : i = a
    · rw [if_pos ia] at e
      exact Or.inl ⟨ia, e⟩
    by_cases ir : i = r
    · rw [if_neg ia, if_pos ir] at e
      exact Or.inr (Or.inl ⟨ir, ia, e⟩)
    rw [if_neg ia, if_neg ir] at e
    by_cases hi : i ≤ n
    · rw [if_pos hi] at e
      by_cases hc : (i ≤ c ∨ n - c < i)
      · rw [if_pos hc] at e
        exact Or.inr (Or.inr (Or.inl ⟨ia, ir, hi, hc, e⟩))
      · rw [if_neg hc] at e
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ia, ir, hi, hc, e⟩)))
    · rw [if_neg hi] at e
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ia, ir, by omega, e⟩)))
  refine ⟨?_, ?_, ?_⟩
  · intro p q s hp hpq hqs hsN hh
    obtain ⟨h1, h2⟩ := hh
    have kp := key p hp (by omega)
    have kq := key q (by omega) (by omega)
    have ks := key s (by omega) hsN
    rcases hr' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases kp with kp | kp | kp | kp | kp <;>
      rcases kq with kq | kq | kq | kq | kq <;>
      rcases ks with ks | ks | ks | ks | ks <;> omega
  · rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    rw [mem_cellsF_iff] at h1
    rw [hw.mem_invDiag] at h2
    omega
  · ext ⟨p, q⟩
    rw [Finset.mem_union, hw.mem_invDiag p q, mem_cellsF_iff]
    simp only [invDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    by_cases hp : 1 ≤ p ∧ p ≤ N
    · by_cases hq : 1 ≤ q ∧ q ≤ N
      · have kp := key p hp.1 hp.2
        have kq := key q hq.1 hq.2
        rcases hr' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases kp with kp | kp | kp | kp | kp <;>
          rcases kq with kq | kq | kq | kq | kq <;> omega
      · omega
    · omega

#print axioms mem_cellsF_iff
#print axioms fixed_terminal_diag

end IG
