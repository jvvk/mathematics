import Orbit84
import Burn84
import Corr84
import Tr84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
def slice (n i j a b : ℕ) := ((sets n i) ×ˢ (sets n j)).filter fun p => (p.1 \ p.2).card = a ∧ (p.2 \ p.1).card = b

theorem act_diff (u : G n) (A B : Sub n) : act u (A \ B) = act u A \ act u B := by
  ext x
  simp only [mem_act, mem_sdiff]

theorem trans_nested {A B C D : Sub n} (hc : A.card = C.card) (hBA : B ⊆ A) (hDC : D ⊆ C)
    (h1 : (A \ B).card = 1) (h3 : (C \ D).card = 1) :
    ∃ u : G n, act u A = C ∧ act u B = D := by
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  obtain ⟨y, hy⟩ := card_eq_one.mp h3
  have hxA : x ∈ A := by
    have : x ∈ A \ B := by rw [hx]; simp
    exact (mem_sdiff.mp this).1
  have hyC : y ∈ C := by
    have : y ∈ C \ D := by rw [hy]; simp
    exact (mem_sdiff.mp this).1
  have hB : B = A \ {x} := by rw [← hx]; exact (Finset.sdiff_sdiff_eq_self hBA).symm
  have hD : D = C \ {y} := by rw [← hy]; exact (Finset.sdiff_sdiff_eq_self hDC).symm
  obtain ⟨u0, hu0⟩ := trans_sub hc
  have hmem : u0 x ∈ C := by
    rw [← hu0]; exact (act_mem u0 A x).mpr hxA
  have hu0x : act u0 {x} = {u0 x} := by simp [act]
  by_cases he : u0 x = y
  · refine ⟨u0, hu0, ?_⟩
    rw [hB, hD, act_diff, hu0, hu0x, he]
  · have hs : Stable C (swap (u0 x) y) := (val_swap hmem hyC he).1
    have hs' : act (swap (u0 x) y) C = C := hs
    have hA' : act (swap (u0 x) y * u0) A = C := by
      rw [act_mul, hu0]; exact hs'
    have h1' : act (swap (u0 x) y * u0) {x} = {y} := by
      rw [act_mul, hu0x]
      have : act (swap (u0 x) y) {u0 x} = {swap (u0 x) y (u0 x)} := by simp [act]
      rw [this, swap_apply_left]
    refine ⟨swap (u0 x) y * u0, hA', ?_⟩
    rw [hB, hD, act_diff, hA', h1']

theorem slice_mass {i j a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hs : (slice n i j a b).Nonempty) :
    Total (slice n i j a b) = fact n := by
  apply burn hs
  · intro p hp g
    simp only [slice, mem_filter, mem_product, mem_sets, fixPair] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    simp only [← act_diff, act_card]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · intro p hp q hq
    rcases p with ⟨A, B⟩
    rcases q with ⟨C, D⟩
    simp only [slice, mem_filter, mem_product, mem_sets] at hp hq
    obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hq
    simp only [fixPair, Prod.mk.injEq]
    interval_cases a <;> interval_cases b
    · have e1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hp3)
      have e2 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hp4)
      have f1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hq3)
      have f2 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hq4)
      have hAB : A = B := subset_antisymm e1 e2
      have hCD : C = D := subset_antisymm f1 f2
      obtain ⟨u, hu⟩ := trans_sub (A := A) (B := C) (by omega)
      refine ⟨u, hu, ?_⟩
      rw [← hAB, ← hCD]; exact hu
    · have e2 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hp3)
      have f2 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hq3)
      obtain ⟨u, h1, h2⟩ := trans_nested (A := B) (B := A) (C := D) (D := C)
        (by omega) e2 f2 hp4 hq4
      exact ⟨u, h2, h1⟩
    · have e2 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hp4)
      have f2 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hq4)
      obtain ⟨u, h1, h2⟩ := trans_nested (A := A) (B := B) (C := C) (D := D)
        (by omega) e2 f2 hp3 hq3
      exact ⟨u, h1, h2⟩
    · obtain ⟨u, h1, h2⟩ := trans_adj (by omega) hp3 hp4 hq3 hq4
      exact ⟨u, h1, h2⟩
  · intro p hp
    simp only [slice, mem_filter] at hp
    exact corr_mass (by rw [hp.2.1]; exact ha) (by rw [hp.2.2]; exact hb)

end Long
