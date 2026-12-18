-- IGRankMoves.lean
import Mathlib
import LeanProofs.InvolutionGrothendieck.IGValid

open IGF

namespace IG

set_option maxHeartbeats 5000000

theorem bounded_crk_swap (N : ℕ) (z z' : Inv) {a b : ℕ} (hab : a < b) (ha : 1 ≤ a)
    (ho : ∀ s, 1 ≤ s → s ≤ N → s ≠ a → s ≠ b → ev z' s = ev z s)
    (h1 : ev z' a = ev z b) (h2 : ev z' b = ev z a) (p q : ℕ) :
    p ≤ N →
    crk z' p q + (if a ≤ p ∧ p < b then (if q < ev z a then 1 else 0) else 0)
      = crk z p q + (if a ≤ p ∧ p < b then (if q < ev z b then 1 else 0) else 0) := by
  induction p with
  | zero =>
    intro _
    have h0 : ¬ (a ≤ 0) := by omega
    simp [crk, h0]
  | succ p ih =>
    intro hp
    have ih := ih (by omega)
    rw [crk_succ, crk_succ]
    by_cases h0 : p + 1 = a
    · subst h0
      split_ifs at ih ⊢ <;> omega
    · by_cases h3 : p + 1 = b
      · subst h3
        split_ifs at ih ⊢ <;> omega
      · have e := ho (p + 1) (by omega) hp h0 h3
        split_ifs at ih ⊢ <;> omega

theorem bounded_rect_case1 (N : ℕ) (v g : Inv) {i j : ℕ} (hij : i < j) (hi : 1 ≤ i)
    (hvi : ev v i = i) (hvj : ev v j = j)
    (hgi : ev g i = j) (hgj : ev g j = i)
    (ho : ∀ s, 1 ≤ s → s ≤ N → s ≠ i → s ≠ j → ev g s = ev v s)
    (p q : ℕ) (hp : p ≤ N) :
    crk g p q = crk v p q + (if i ≤ p ∧ p < j ∧ i ≤ q ∧ q < j then 1 else 0) := by
  have h := bounded_crk_swap N v g hij hi ho (by rw [hgi, hvj]) (by rw [hgj, hvi]) p q hp
  rw [hvi, hvj] at h
  split_ifs at h ⊢ <;> omega

theorem bounded_rect_case2 (N : ℕ) (v g : Inv) {a b d : ℕ} (hab : a < b) (hbd : b < d)
    (ha : 1 ≤ a)
    (hva : ev v a = b) (hvb : ev v b = a) (hvd : ev v d = d)
    (hga : ev g a = d) (hgb : ev g b = b) (hgd : ev g d = a)
    (ho : ∀ s, 1 ≤ s → s ≤ N → s ≠ a → s ≠ b → s ≠ d → ev g s = ev v s)
    (p q : ℕ) :
    p ≤ N →
    crk g p q = crk v p q +
      (if (a ≤ p ∧ p < b ∧ b ≤ q ∧ q < d) ∨ (b ≤ p ∧ p < d ∧ a ≤ q ∧ q < d)
        then 1 else 0) := by
  induction p with
  | zero =>
    intro _
    have h0 : ¬ (a ≤ 0) := by omega
    have h1 : ¬ (b ≤ 0) := by omega
    simp [crk, h0, h1]
  | succ p ih =>
    intro hp
    have ih := ih (by omega)
    rw [crk_succ, crk_succ]
    by_cases h0 : p + 1 = a
    · subst h0
      split_ifs at ih ⊢ <;> omega
    · by_cases h3 : p + 1 = b
      · subst h3
        split_ifs at ih ⊢ <;> omega
      · by_cases h4 : p + 1 = d
        · subst h4
          split_ifs at ih ⊢ <;> omega
        · have e := ho (p + 1) (by omega) hp h0 h3 h4
          split_ifs at ih ⊢ <;> omega

theorem bounded_rect_case1_le (N : ℕ) (v g : Inv) {i j : ℕ} (hij : i < j) (hi : 1 ≤ i)
    (hvi : ev v i = i) (hvj : ev v j = j)
    (hgi : ev g i = j) (hgj : ev g j = i)
    (ho : ∀ s, 1 ≤ s → s ≤ N → s ≠ i → s ≠ j → ev g s = ev v s)
    (p q : ℕ) (hp : p ≤ N) :
    crk v p q ≤ crk g p q := by
  have := bounded_rect_case1 N v g hij hi hvi hvj hgi hgj ho p q hp
  omega

theorem bounded_rect_case2_le (N : ℕ) (v g : Inv) {a b d : ℕ} (hab : a < b) (hbd : b < d)
    (ha : 1 ≤ a)
    (hva : ev v a = b) (hvb : ev v b = a) (hvd : ev v d = d)
    (hga : ev g a = d) (hgb : ev g b = b) (hgd : ev g d = a)
    (ho : ∀ s, 1 ≤ s → s ≤ N → s ≠ a → s ≠ b → s ≠ d → ev g s = ev v s)
    (p q : ℕ) (hp : p ≤ N) :
    crk v p q ≤ crk g p q := by
  have := bounded_rect_case2 N v g hab hbd ha hva hvb hvd hga hgb hgd ho p q hp
  omega

#print axioms bounded_crk_swap
#print axioms bounded_rect_case1
#print axioms bounded_rect_case2
#print axioms bounded_rect_case1_le
#print axioms bounded_rect_case2_le

end IG
