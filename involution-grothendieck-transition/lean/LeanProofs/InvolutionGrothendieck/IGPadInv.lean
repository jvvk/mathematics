import LeanProofs.InvolutionGrothendieck.IGPad
open IGF
namespace IG

theorem pad_inv {B N : ℕ} {x : Inv} (h : B ≤ N) (hx : x ∈ allInvs B) :
    Pad B N x ∈ allInvs N ∧ Agrees B x (Pad B N x) ∧ FixTail B N (Pad B N x) := by
  refine ⟨?_, ?_, ?_⟩
  · apply mem_allInvs_of
    · simp [Pad]
    · intro i h1 h2
      rw [ev_pad h1 h2]
      by_cases hi : i ≤ B
      · rw [if_pos hi]
        have := ev_range hx h1 hi
        omega
      · rw [if_neg hi]; omega
    · intro i h1 h2
      rw [ev_pad h1 h2]
      by_cases hi : i ≤ B
      · rw [if_pos hi]
        have hr := ev_range hx h1 hi
        rw [ev_pad (by omega) (by omega), if_pos hr.2]
        exact ev_invol hx h1 hi
      · rw [if_neg hi, ev_pad h1 h2, if_neg hi]
  · intro a h1 h2
    rw [ev_pad h1 (by omega), if_pos h2]
  · intro a h1 h2
    rw [ev_pad (by omega) h2, if_neg (by omega)]

theorem unpad {B N : ℕ} {y : Inv} (h : B ≤ N) (hy : y ∈ allInvs N) (ht : FixTail B N y) :
    ∃ x ∈ allInvs B, Pad B N x = y := by
  have hmap : ∀ a, 1 ≤ a → a ≤ B → 1 ≤ ev y a ∧ ev y a ≤ B := by
    intro a h1 h2
    have hr := ev_range hy h1 (by omega)
    refine ⟨hr.1, ?_⟩
    by_contra hc
    have e := ht (ev y a) (by omega) hr.2
    have e2 := ev_invol hy h1 (by omega)
    rw [e] at e2
    omega
  have hmem : Pad B B y ∈ allInvs B := by
    apply mem_allInvs_of
    · simp [Pad]
    · intro i h1 h2
      rw [ev_pad h1 h2, if_pos h2]
      exact hmap i h1 h2
    · intro i h1 h2
      rw [ev_pad h1 h2, if_pos h2]
      have hr := hmap i h1 h2
      rw [ev_pad hr.1 hr.2, if_pos hr.2]
      exact ev_invol hy h1 (by omega)
  refine ⟨Pad B B y, hmem, ?_⟩
  have hp := (pad_inv h hmem).1
  apply ev_ext hp hy
  intro a h1 h2
  rw [ev_pad h1 h2]
  by_cases ha : a ≤ B
  · rw [if_pos ha, ev_pad h1 ha, if_pos ha]
  · rw [if_neg ha, ht a (by omega) h2]

#print axioms pad_inv
#print axioms unpad
