import LeanProofs.InvolutionGrothendieck.IGPad

namespace IG
open IGF

theorem rank_tail {B N : ℕ} {x y : Inv} (hx : x ∈ allInvs N) (hy : y ∈ allInvs N)
    (hx' : FixTail B N x) (hy' : FixTail B N y) {p q : ℕ} (hp : p ≤ N) (hq : q ≤ N)
    (hc : B ≤ p ∨ B ≤ q) : crk x p q = crk y p q := by
  have key : ∀ p q, p ≤ N → q ≤ N → B ≤ p → crk x p q = crk y p q := by
    intro p q hp hq hB
    have hoff : ∀ a, B < a → a ≤ N → (q < ev x a ↔ q < ev y a) := by
      intro a h1 h2
      rw [hx' a h1 h2, hy' a h1 h2]
    exact crk_tail_eq hx hy hoff hq (N - p) p (by omega) hB
  rcases hc with h | h
  · exact key p q hp hq h
  · have s1 := crk_symm hx p hp q hq
    have s2 := crk_symm hy p hp q hq
    have := key q p hq hp h
    omega

theorem k_tail {B N : ℕ} {y x : Inv} {H : List Inv} (hy : y ∈ allInvs N)
    (ht : FixTail B N y) (hh : ∀ h ∈ H, h ∈ allInvs N ∧ FixTail B N h)
    (hx : x ∈ Kset N y H) : FixTail B N x := by
  obtain ⟨hxN, hge, heq⟩ := mem_Kset.mp hx
  have hxy : ∀ p q, p ≤ N → q ≤ N → B ≤ p → crk x p q = crk y p q := by
    intro p q hp hq hBp
    apply heq p q hp hq
    intro hm
    rw [mem_Rset_iff hp hq] at hm
    obtain ⟨g, hg, hne⟩ := hm
    exact hne (rank_tail (hh g hg).1 hy (hh g hg).2 ht hp hq (Or.inl hBp))
  intro i hBi hiN
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have key2 : ∀ q, q ≤ N → (q < ev x (j+1) ↔ q < ev y (j+1)) := by
    intro q hq
    have h1 := crk_succ x j q
    have h2 := crk_succ y j q
    have e1 := hxy j q (by omega) hq (by omega)
    have e2 := hxy (j+1) q hiN hq (by omega)
    by_cases a : q < ev x (j+1) <;> by_cases b : q < ev y (j+1)
    · exact iff_of_true a b
    · rw [if_pos a] at h1
      rw [if_neg b] at h2
      exfalso; omega
    · rw [if_neg a] at h1
      rw [if_pos b] at h2
      exfalso; omega
    · exact iff_of_false a b
  have hyt := ht (j+1) hBi hiN
  have he := ev_range hxN (by omega : 1 ≤ j+1) hiN
  have A := key2 (ev x (j+1)) he.2
  have Bq := key2 (j+1) hiN
  rw [hyt] at A Bq
  have h3 : ¬ ev x (j+1) < j+1 := fun h => lt_irrefl _ (A.mpr h)
  have h4 : ¬ j+1 < ev x (j+1) := fun h => lt_irrefl _ (Bq.mp h)
  omega

end IG

#print axioms IG.rank_tail
#print axioms IG.k_tail
