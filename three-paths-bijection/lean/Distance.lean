import PathDefs
import Heights
import Rotate
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem pos_iff {L x y r : ℕ} {w : Rows} (hL : 0 < L) (_hw : Pair L x y w) (hN : ht L w (2*L) = 2) (hr : r < 2*L) :
    pos L w r ↔ ∀ k, 1 ≤ k → k ≤ 2*L → 1 ≤ ht L (turn L r w) k := by
  have h0 : ht L w 0 = 0 := by simp [ht, H]
  simp only [pos, TwoStarts.Good]
  constructor
  · rintro ⟨_, h1, h2⟩ k hk1 hk2
    rw [ht_turn hL hr hk2]
    unfold ThreePaths.R
    split_ifs with h
    · have := h1 (r+k) (by omega) h
      omega
    · have := h2 (r+k-2*L) (by omega)
      omega
  · intro h
    refine ⟨hr, ?_, ?_⟩
    · intro i hi hi2
      have := h (i-r) (by omega) (by omega)
      rw [ht_turn hL hr (by omega)] at this
      unfold ThreePaths.R at this
      rw [ite_eq_left (by omega)] at this
      have e : r + (i-r) = i := by omega
      rw [e] at this
      omega
    · intro i hi
      have := h (2*L - r + i) (by omega) (by omega)
      rw [ht_turn hL hr (by omega)] at this
      unfold ThreePaths.R at this
      split_ifs at this with hh
      · have e : r + (2*L - r + i) = 2*L := by omega
        obtain rfl : i = 0 := by omega
        rw [e, hN] at this
        omega
      · have e2 : r + (2*L - r + i) - 2*L = i := by omega
        rw [e2, hN] at this
        omega

theorem distance {L x y r j : ℕ} {w : Rows} (hL : 0 < L) (hw : Pair L x y w) (hN : ht L w (2*L) = 2) (hr : pos L w r) (hj : pos L w ((r+j)%(2*L))) (hjp : 0 < j) (hjl : j < 2*L) :
    (eligible L w r ↔ j ≤ L) ∧ (j ≤ L → (ht L (turn L r w) L = 1 ↔ j = L)) := by
  have hv : Pair L x y (turn L r w) := turn_pair hL hw
  have hNv : ht L (turn L r w) (2*L) = 2 := by
    have h1 := ht_total hL hw
    have h2 := ht_total hL hv
    omega
  have hr1 : r < 2*L := by
    have := hr
    simp only [pos, TwoStarts.Good] at this
    exact this.1
  have hpv : pos L (turn L r w) j := by
    rw [pos_iff hL hv hNv hjl, turn_add hL hw]
    exact (pos_iff hL hw hN (Nat.mod_lt _ (by omega))).1 hj
  have hge : ∀ k, 1 ≤ k → k ≤ 2*L → 1 ≤ ht L (turn L r w) k :=
    (pos_iff hL hw hN hr1).1 hr
  have hpv' := hpv
  simp only [pos, TwoStarts.Good] at hpv'
  obtain ⟨_, h1, h2⟩ := hpv'
  have h0 : ht L (turn L r w) 0 = 0 := by simp [ht, H]
  have hj1 : ht L (turn L r w) j = 1 := by
    have := h2 0 (by omega)
    have := hge j (by omega) (by omega)
    omega
  have hlt : ∀ i, j < i → i ≤ 2*L → 2 ≤ ht L (turn L r w) i := fun i a b => by
    have := h1 i a b
    omega
  refine ⟨⟨fun he => ?_, fun hjL => ?_⟩, fun hjL => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    obtain ⟨_, _, _, _, _, _, _, h7⟩ := he
    have : 2 ≤ ht L (turn L r w) j := h7 j (by omega) (by omega)
    omega
  · have hv' := hv
    obtain ⟨⟨hb1, -, -⟩, ⟨hb2, -, -⟩⟩ := hv'
    have b1 := hb1 0
    have b2 := hb2 0
    have hs : ht L (turn L r w) 1 = (turn L r w).1 0 - (turn L r w).2 0 := by
      simp [ht, H]
    have h11 := hge 1 (by omega) (by omega)
    refine ⟨hr1, by omega, by omega, hb1, hb2, hNv, ?_, ?_⟩
    · intro k hk1 hk2
      exact hge k hk1 (by omega)
    · intro k hk1 hk2
      exact hlt k (by omega) hk2
  · by_contra hc
    have := hlt L (by omega) (by omega)
    omega
  · subst h
    exact hj1

end KN
