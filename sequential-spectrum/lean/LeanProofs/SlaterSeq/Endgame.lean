/-
Slater's Conjecture 17: the deterministic end of the proof (last page of Section 6).
Once every vertex except a few small ones carries its affine number, the protected vertices are good,
the shift `u` is not positive, and `k` is one of the prescribed values.
-/
import Mathlib

namespace SlaterSeq

open Finset

/-- **Protected vertices are good.** A vertex `a` with a number in `[1, W]` cannot be joined to `z i` for
more than `W` indices `i` whose windows `[z i - W, z i]` are disjoint and lie in `Y`, if at most `W`
vertices are bad: some window is entirely good, and the edge to its end repeats a vertex number. -/
theorem no_small_protected {ι : Type*} {I : Finset ι} {z : ι → ℤ} {W : ℕ} {u v : ℤ} {Y : Set ℤ}
    {g : ℤ → ℤ} {bad : Finset ℤ} (hgood : ∀ y ∈ Y, y ∉ bad → g y = y - u)
    (hbad : #bad ≤ W) (hI : W < #I) (hwin : ∀ i ∈ I, Set.Icc (z i - W) (z i) ⊆ Y)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.Icc (z i - W) (z i)) (Set.Icc (z j - W) (z j)))
    (hv : 1 ≤ v) (hvW : v ≤ W) (hpos : ∀ i ∈ I, v ≤ z i - u)
    (hedge : ∀ i ∈ I, ∀ y ∈ Y, |g (z i) - v| ≠ g y) : False := by
  -- some window contains no bad vertex
  obtain ⟨i, hi, hclean⟩ : ∃ i ∈ I, ∀ y ∈ Set.Icc (z i - W) (z i), y ∉ bad := by
    by_contra! h
    choose! b hb hb' using h
    obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (hbad.trans_lt hI) (f := b) (fun i hi ↦ hb' i hi)
    exact Set.disjoint_left.1 (hdisj i hi j hj hij) (hb i hi) (he ▸ hb j hj)
  have hz : z i ∈ Set.Icc (z i - W) (z i) := ⟨by omega, le_rfl⟩
  have hzv : z i - v ∈ Set.Icc (z i - W) (z i) := ⟨by omega, by omega⟩
  have h1 := hgood _ (hwin i hi hz) (hclean _ hz)
  have h2 := hgood _ (hwin i hi hzv) (hclean _ hzv)
  refine hedge i hi _ (hwin i hi hzv) ?_
  have := hpos i hi
  rw [h1, h2, abs_of_nonneg (by omega)]
  ring

/-- **The value of `k`.** With `N - 1`, `N` and `n` good, and `N + u - 1` good when `u > 0`, the labels
force `u = 1 - s` with `s` prescribed and `k = s`. Here `U` meets the non-positive integers exactly
in the numbers `1 - s`. -/
theorem k_mem_of_shape {S : Finset ℕ} {U : Set ℤ} {g : ℤ → ℤ} {N n u : ℤ} {k : ℕ}
    (hU : ∀ w ∈ U, w ≤ 0 → ∃ s ∈ S, w = 1 - (s : ℤ)) (hu : u ∈ U)
    (hX : g (N - 1) = N - 1) (hN : g N = N - u) (hn : g n = n - u)
    (hQ : 0 < u → g (N + u - 1) = N + u - 1 - u) (hinj : 0 < u → g (N + u - 1) ≠ g (N - 1))
    (hlow : (k : ℤ) ≤ |g N - g (N - 1)|) (hhigh : g n ≤ k + n - 1) : k ∈ S := by
  have hu0 : u ≤ 0 := by
    by_contra! h
    exact hinj h (by rw [hQ h, hX]; ring)
  obtain ⟨s, hs, rfl⟩ := hU u hu hu0
  rw [hN, hX, show N - (1 - (s : ℤ)) - (N - 1) = s by ring, abs_of_nonneg (by positivity)] at hlow
  rw [hn] at hhigh
  have : k = s := by omega
  exact this ▸ hs

end SlaterSeq
