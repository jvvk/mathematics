import PathDefs
import Distance
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem unique_base_aux {L x y : ℕ} {w : Rows} (hL : 0 < L) (hw : Pair L x y w)
    (hN : ht L w (2*L) = 2) (i j : ℕ) (hij : i < j)
    (hg : ∀ k, pos L w k ↔ k = i ∨ k = j) :
    ∃! r : ℕ, eligible L w r ∧ ¬ extra L w r := by
  have hpi : pos L w i := (hg i).2 (Or.inl rfl)
  have hpj : pos L w j := (hg j).2 (Or.inr rfl)
  have hj2 : j < 2*L := hpj.1
  have hi2 : i < 2*L := hpi.1
  have ex_pos : ∀ r, eligible L w r → r = i ∨ r = j := by
    intro r hr
    obtain ⟨hr1, hT⟩ := hr
    obtain ⟨_, _, _, _, _, hb1, hb2⟩ := hT
    apply (hg r).1
    rw [pos_iff hL hw hN hr1]
    intro k hk1 hk2
    show 1 ≤ H L (turn L r w).1 (turn L r w).2 k
    by_cases h : k ≤ L
    · exact hb1 k hk1 h
    · have := hb2 k (by omega) hk2
      omega
  have hm1 : (i + (j - i)) % (2*L) = j := by
    have : i + (j - i) = j := by omega
    rw [this, Nat.mod_eq_of_lt hj2]
  have hm2 : (j + (2*L - (j - i))) % (2*L) = i := by
    have : j + (2*L - (j - i)) = i + 2*L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
  have h1 := distance hL hw hN hpi (by rw [hm1]; exact hpj) (by omega : 0 < j - i)
    (by omega : j - i < 2*L)
  have h2 := distance hL hw hN hpj (by rw [hm2]; exact hpi) (by omega : 0 < 2*L - (j - i))
    (by omega : 2*L - (j - i) < 2*L)
  obtain ⟨e1, f1⟩ := h1
  obtain ⟨e2, f2⟩ := h2
  rcases lt_trichotomy (j - i) L with h | h | h
  · have hei : eligible L w i := e1.2 (by omega)
    have hej : ¬ eligible L w j := fun hh => by have := e2.1 hh; omega
    refine ⟨i, ⟨hei, ?_⟩, fun r hr => ?_⟩
    · rintro ⟨_, h3⟩
      have := (f1 (by omega)).1 h3
      omega
    · rcases ex_pos r hr.1 with h4 | h4
      · exact h4
      · rw [h4] at hr
        exact absurd hr.1 hej
  · have hei : eligible L w i := e1.2 (by omega)
    have hjex : extra L w j := by
      refine ⟨by omega, (f2 (by omega)).2 (by omega)⟩
    refine ⟨i, ⟨hei, ?_⟩, fun r hr => ?_⟩
    · rintro ⟨h3, _⟩
      omega
    · rcases ex_pos r hr.1 with h4 | h4
      · exact h4
      · rw [h4] at hr
        exact absurd hjex hr.2
  · have hej : eligible L w j := e2.2 (by omega)
    have hei : ¬ eligible L w i := fun hh => by have := e1.1 hh; omega
    refine ⟨j, ⟨hej, ?_⟩, fun r hr => ?_⟩
    · rintro ⟨_, h3⟩
      have := (f2 (by omega)).1 h3
      omega
    · rcases ex_pos r hr.1 with h4 | h4
      · rw [h4] at hr
        exact absurd hr.1 hei
      · exact h4

theorem unique_base {L x y : ℕ} {w : Rows} (hL : 0 < L) (hw : Pair L x y w)
    (hN : ht L w (2*L) = 2) :
    ∃! r : ℕ, eligible L w r ∧ ¬ extra L w r := by
  have h0 : ht L w 0 = 0 := by simp [ht, H]
  have hs : ∀ k, k < 2*L → ht L w (k+1) ≤ ht L w k + 1 :=
    fun k _ => (ht_steps hw k).2
  obtain ⟨i, j, hij, hg⟩ := TwoStarts.two_good (ht L w) (2*L) h0 hN hs (by omega)
  have hg' : ∀ k, pos L w k ↔ k = i ∨ k = j := hg
  rcases lt_or_gt_of_ne hij with h | h
  · exact unique_base_aux hL hw hN i j h hg'
  · exact unique_base_aux hL hw hN j i h (fun k => by rw [hg' k, or_comm])

end KN
