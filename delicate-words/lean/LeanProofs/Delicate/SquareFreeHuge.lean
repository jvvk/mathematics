/-
# Very long periods

If the two end letters of a gap are changed at places that are not next to a long match, no
square of a huge period can meet the filled gap.
-/
import LeanProofs.Delicate.SquareFreeCount

namespace Delicate.Ternary

/-- The place `i` belongs to a mismatch at displacement `p ≥ 100000` next to `p / 4` matches. -/
def Marked (x : Word) (i : ℕ) : Prop :=
  ∃ p z, 100000 ≤ p ∧ (z = i ∨ z + p = i) ∧ z + p < x.length ∧ x[z]? ≠ x[z + p]? ∧
    ((∃ k, p ≤ 4 * k ∧ k ≤ z ∧ ∀ y, z - k ≤ y → y < z → x[y]? = x[y + p]?) ∨
      ∃ k, p ≤ 4 * k ∧ z + p + k < x.length ∧ ∀ y, z < y → y ≤ z + k → x[y]? = x[y + p]?)

/-- `w` agrees with `x` outside `[i, j]` and differs from it at `i` and at `j`. A square of huge
period in `w` that meets `[i, j]` makes one of the two ends marked. -/
theorem no_huge {x w : Word} {i j s p : ℕ} (hlen : w.length = x.length) (hij : i < j)
    (hj : j < x.length) (hout : ∀ y, y < i ∨ j < y → w[y]? = x[y]?) (hi' : w[i]? ≠ x[i]?)
    (hj' : w[j]? ≠ x[j]?) (hm : j - i < 1100) (hp : 100000 ≤ p) (hs : s + 2 * p ≤ w.length)
    (hsq : ∀ y, s ≤ y → y < s + p → w[y]? = w[y + p]?) (h1 : i < s + 2 * p) (h2 : s ≤ j) :
    Marked x i ∨ Marked x j := by
  -- a mismatch at an end, with matches before it
  have before : ∀ e z, (e = i ∨ e = j) → (z = e ∨ z + p = e) → s ≤ z → z < s + p →
      (∀ y, y ≠ e → (y = z ∨ y = z + p) → y < i ∨ j < y) →
      ((∃ k, p ≤ 4 * k ∧ k ≤ z ∧ s ≤ z - k ∧
        ∀ y, z - k ≤ y → y < z → (y < i ∨ j < y) ∧ (y + p < i ∨ j < y + p)) ∨
       ∃ k, p ≤ 4 * k ∧ z + k < s + p ∧
        ∀ y, z < y → y ≤ z + k → (y < i ∨ j < y) ∧ (y + p < i ∨ j < y + p)) → Marked x e := by
    intro e z he hz hs1 hs2 hother hk
    refine ⟨p, z, hp, hz, by omega, ?_, ?_⟩
    · have h := hsq z hs1 hs2
      have hne : w[e]? ≠ x[e]? := by rcases he with rfl | rfl <;> assumption
      rcases hz with rfl | hz
      · rw [hout (z + p) (hother _ (by omega) (Or.inr rfl))] at h
        exact fun h' => hne (h.trans h'.symm)
      · rw [hout z (hother _ (by omega) (Or.inl rfl)), hz] at h
        rw [hz]
        exact fun h' => hne (h.symm.trans h')
    · rcases hk with ⟨k, hk1, hk2, hk3, hk4⟩ | ⟨k, hk1, hk2, hk4⟩
      · refine Or.inl ⟨k, hk1, hk2, fun y hy hy' => ?_⟩
        obtain ⟨a1, a2⟩ := hk4 y hy hy'
        rw [← hout _ a1, ← hout _ a2]
        exact hsq y (by omega) (by omega)
      · refine Or.inr ⟨k, hk1, by omega, fun y hy hy' => ?_⟩
        obtain ⟨a1, a2⟩ := hk4 y hy hy'
        rw [← hout _ a1, ← hout _ a2]
        exact hsq y (by omega) (by omega)
  set k := (p + 3) / 4 with hk
  have hk4 : p ≤ 4 * k := by omega
  have hk5 : 4 * k ≤ p + 3 := by omega
  -- a mismatch with `k` free places before or after it, inside the first half of the square
  by_cases c1 : i < s + p
  · by_cases c2 : s + k ≤ i
    · -- `i` in the first half with room before it
      by_cases c3 : i ≤ j - p ∧ p ≤ j
      · omega
      · refine Or.inl (before i i (Or.inl rfl) (Or.inl rfl) (by omega) c1
          (fun y hy hy' => by omega) (Or.inl ⟨k, hk4, by omega, by omega, fun y hy hy' => ?_⟩))
        omega
    · by_cases c4 : j < s + p
      · -- the gap lies near the start of the first half: use `j` and the places after it
        exact Or.inr (before j j (Or.inr rfl) (Or.inl rfl) h2 c4
          (fun y hy hy' => by omega) (Or.inr ⟨k, hk4, by omega, fun y hy hy' => by omega⟩))
      · omega
  · -- the gap lies in the second half
    by_cases c2 : s + p + k ≤ i
    · exact Or.inl (before i (i - p) (Or.inl rfl) (Or.inr (by omega)) (by omega) (by omega)
        (fun y hy hy' => by omega) (Or.inl ⟨k, hk4, by omega, by omega, fun y hy hy' => by omega⟩))
    · exact Or.inr (before j (j - p) (Or.inr rfl) (Or.inr (by omega)) (by omega) (by omega)
        (fun y hy hy' => by omega) (Or.inr ⟨k, hk4, by omega, fun y hy hy' => by omega⟩))

end Delicate.Ternary
