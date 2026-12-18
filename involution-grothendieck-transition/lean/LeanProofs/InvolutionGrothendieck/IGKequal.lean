import Mathlib
import LeanProofs.InvolutionGrothendieck.IGPull
import LeanProofs.InvolutionGrothendieck.IGGenerators

open IGF

namespace IG

theorem mem_Rset_gen {N : ℕ} {y : Inv} {G : List Inv} {c : ℕ × ℕ} :
    c ∈ Rset N y G ↔ c ∈ cells N ∧ ∃ g ∈ G, crk g c.1 c.2 ≠ crk y c.1 c.2 := by
  unfold Rset
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hc⟩
    rw [List.mem_filter] at hc
    exact ⟨hc.1, g, hg, by simpa using hc.2⟩
  · rintro ⟨hc, g, hg, hne⟩
    exact ⟨g, hg, List.mem_filter.2 ⟨hc, by simpa using hne⟩⟩

theorem Kset_congr {N : ℕ} {v : Inv} {H G : List Inv}
    (hHG : ∀ h, h ∈ H ↔ h ∈ G) : Kset N v H = Kset N v G := by
  have h : ∀ c, (Rset N v H).contains c = (Rset N v G).contains c := by
    intro c
    apply Bool.eq_iff_iff.2
    rw [contains_Rset, contains_Rset, mem_Rset_gen, mem_Rset_gen]
    constructor
    · rintro ⟨hc, g, hg, hn⟩
      exact ⟨hc, g, (hHG g).1 hg, hn⟩
    · rintro ⟨hc, g, hg, hn⟩
      exact ⟨hc, g, (hHG g).2 hg, hn⟩
  simp only [Kset]
  apply List.filter_congr
  intro x _
  simp only [h]

theorem Kset_toFinset_congr {N : ℕ} {v : Inv} {H G : List Inv}
    (hHG : ∀ h, h ∈ H ↔ h ∈ G) : (Kset N v H).toFinset = (Kset N v G).toFinset := by
  rw [Kset_congr hHG]

theorem mem_phiMinus_free {n N : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hA : Admissible n N y j k) (v : Inv) :
    v ∈ phiMinus N y j ↔ ∃ i, FreeIn y i j ∧ tau y i j = v := by
  obtain ⟨hn, hy, _, hj1, hjk, hkn, hev⟩ := hA
  have key : ∀ i, 1 ≤ i → i < j →
      (linv N (tau y i j) = linv N y + 1 ↔ FreeIn y i j) :=
    fun i h1 h2 => hF.1 y hy i j h1 h2 (by omega) (by rw [hev]; exact hjk)
  unfold phiMinus
  rw [List.mem_dedup, List.mem_filter, List.mem_map]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hl⟩
    rw [mem_idx_lt] at hi
    exact ⟨i, (key i hi.1 hi.2.2).1 hl, rfl⟩
  · rintro ⟨i, hf, rfl⟩
    have h1 : 1 ≤ i := hf.1
    have h2 : i < j := hf.2.1
    exact ⟨⟨i, (mem_idx_lt N j i).2 ⟨h1, by omega, h2⟩, rfl⟩, (key i h1 h2).2 hf⟩

theorem mem_phiPlus_free {n N : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hA : Admissible n N y j k) (v : Inv) :
    v ∈ phiPlus N y k ↔ ∃ l, FreeOut N y k l ∧ tau y k l = v := by
  have hek := adm_ev_k hA
  obtain ⟨hn, hy, _, hj1, hjk, hkn, hev⟩ := hA
  have key : ∀ l, k < l → l ≤ N →
      (linv N (tau y k l) = linv N y + 1 ↔ FreeOut N y k l) :=
    fun l h1 h2 => hF.2 y hy k l (by omega) h1 h2 (by omega)
  unfold phiPlus
  rw [List.mem_dedup, List.mem_filter, List.mem_map]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hl2⟩
    rw [mem_idx_gt] at hl
    exact ⟨l, (key l hl.2.2 hl.2.1).1 hl2, rfl⟩
  · rintro ⟨l, hf, rfl⟩
    have h1 : k < l := hf.1.2.1
    have h2 : l ≤ N := hf.2
    exact ⟨⟨l, (mem_idx_gt N k l).2 ⟨by omega, h2, h1⟩, rfl⟩, (key l h1 h2).2 hf⟩

#print axioms Kset_congr
#print axioms Kset_toFinset_congr
#print axioms mem_phiMinus_free
#print axioms mem_phiPlus_free

end IG
