import PathDefs
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem ht_total {L x y : ℕ} {w : Rows} (_hL : 0 < L) (hw : Pair L x y w) :
    ht L w (2*L) = 2 * (x : ℤ) - y := by
  have e1 : ∑ i ∈ range L, w.1 (i % L) = (x : ℤ) := by
    rw [← hw.1.2.2]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]
  have e2 : ∑ i ∈ range L, w.1 ((L + i) % L) = (x : ℤ) := by
    rw [← e1]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_mod_left]
  have h1 : ∑ i ∈ range (2*L), w.1 (i % L) = 2 * (x : ℤ) := by
    have h2 : 2 * L = L + L := by omega
    rw [h2, Finset.sum_range_add, e1, e2]
    ring
  simp only [ht, H]
  rw [Finset.sum_sub_distrib, h1, hw.2.2.2]

theorem ht_steps {L x y : ℕ} {w : Rows} (hw : Pair L x y w) (i : ℕ) :
    ht L w i - 1 ≤ ht L w (i+1) ∧ ht L w (i+1) ≤ ht L w i + 1 := by
  simp only [ht, H]
  rw [Finset.sum_range_succ]
  have h1 := hw.1.1 (i % L)
  have h2 := hw.2.1 i
  omega

theorem ht_turn {L r k : ℕ} {w : Rows} (hL : 0 < L) (hr : r < 2*L) (hk : k ≤ 2*L) :
    ht L (turn L r w) k = ThreePaths.R (ht L w) (2*L) r k := by
  have hH : ∀ j, ht L w j = ∑ i ∈ range j, (w.1 (i % L) - w.2 i) := fun j => rfl
  have key : ∀ i, i < 2*L →
      (shift L r w.1 (i % L) - shift (2*L) r w.2 i)
        = (w.1 (((r+i) % (2*L)) % L) - w.2 ((r+i) % (2*L))) := by
    intro i hi
    have h1 : i % L < L := Nat.mod_lt _ hL
    simp only [shift]
    rw [ite_eq_left h1, ite_eq_left hi, Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl), Nat.add_mod_mod]
  have hS : ht L (turn L r w) k
      = ∑ i ∈ range k, (w.1 (((r+i) % (2*L)) % L) - w.2 ((r+i) % (2*L))) := by
    simp only [ht, H, turn]
    apply Finset.sum_congr rfl
    intro i hi
    exact key i (by have := Finset.mem_range.1 hi; omega)
  rw [hS]
  unfold ThreePaths.R
  split_ifs with h
  · have e : ∑ i ∈ range k, (w.1 (((r+i) % (2*L)) % L) - w.2 ((r+i) % (2*L)))
        = ∑ i ∈ range k, (w.1 ((r+i) % L) - w.2 (r+i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.1 hi
      have h3 : r + i < 2*L := by omega
      rw [Nat.mod_eq_of_lt h3]
    have h := Finset.sum_range_add (fun j : ℕ => w.1 (j % L) - w.2 j) r k
    beta_reduce at h
    rw [e]
    simp only [hH]
    linarith [h]
  · obtain ⟨e, he⟩ : ∃ e, k = (2*L - r) + e := ⟨k - (2*L - r), by omega⟩
    subst he
    have e1 : ∑ x ∈ range (2*L - r), (w.1 (((r+x) % (2*L)) % L) - w.2 ((r+x) % (2*L)))
        = ht L w (2*L) - ht L w r := by
      have c : ∑ x ∈ range (2*L - r), (w.1 (((r+x) % (2*L)) % L) - w.2 ((r+x) % (2*L)))
          = ∑ x ∈ range (2*L - r), (w.1 ((r+x) % L) - w.2 (r+x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have := Finset.mem_range.1 hx
        have h3 : r + x < 2*L := by omega
        rw [Nat.mod_eq_of_lt h3]
      have h := Finset.sum_range_add (fun j : ℕ => w.1 (j % L) - w.2 j) r (2*L - r)
      rw [show r + (2*L - r) = 2*L by omega] at h

      rw [c]
      simp only [hH]
      linarith [h]
    have e2 : ∑ x ∈ range e, (w.1 (((r+(2*L-r+x)) % (2*L)) % L) - w.2 ((r+(2*L-r+x)) % (2*L)))
        = ht L w e := by
      rw [hH]
      apply Finset.sum_congr rfl
      intro x hx
      have := Finset.mem_range.1 hx
      have h3 : r + (2*L - r + x) = 2*L + x := by omega
      rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x < 2*L)]
    have h4 : r + (2*L - r + e) - 2*L = e := by omega
    rw [h4, Finset.sum_range_add, e1, e2]
    ring

end KN
