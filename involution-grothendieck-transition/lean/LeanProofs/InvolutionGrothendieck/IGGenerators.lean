import Mathlib
import LeanProofs.InvolutionGrothendieck.IGFreeTop

open IGF

namespace IG

/-- Cited HMP free-rise law, stated at level `N` (referenced input, not proved here). -/
def FreeLaw (N : ℕ) : Prop :=
  (∀ y ∈ allInvs N, ∀ i j, 1 ≤ i → i < j → j ≤ N → j ≤ ev y j →
      (linv N (tau y i j) = linv N y + 1 ↔ FreeIn y i j)) ∧
  (∀ y ∈ allInvs N, ∀ k l, 1 ≤ k → k < l → l ≤ N → ev y k ≤ k →
      (linv N (tau y k l) = linv N y + 1 ↔ FreeOut N y k l))

theorem gen_ev_invol {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ N) : ev y (ev y i) = i := by
  unfold allInvs at hy
  rw [List.mem_filter] at hy
  have h := hy.2
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have h3 := h (i - 1) (by omega)
  rwa [Nat.sub_add_cancel h1] at h3

theorem mem_idx_lt (N j i : ℕ) :
    i ∈ ((idxs N).filter (· < j)) ↔ 1 ≤ i ∧ i ≤ N ∧ i < j := by
  unfold idxs
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨i - 1, by omega, by omega⟩, h3⟩

theorem mem_idx_gt (N k i : ℕ) :
    i ∈ ((idxs N).filter (· > k)) ↔ 1 ≤ i ∧ i ≤ N ∧ k < i := by
  unfold idxs
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨i - 1, by omega, by omega⟩, h3⟩

theorem adm_ev_k {n N : ℕ} {y : Inv} {j k : ℕ} (hA : Admissible n N y j k) :
    ev y k = j := by
  obtain ⟨hn, hy, _, hj1, hjk, hkn, hev⟩ := hA
  have h := gen_ev_invol hy hj1 (by omega)
  rw [hev] at h
  exact h

theorem mem_phiMinus {n N c : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hw : WForm n N c y) (hA : Admissible n N y j k) (v : Inv) :
    v ∈ phiMinus N y j ↔
      ((c < j ∧ j ≤ n - c ∧ k = j) ∧ c + 1 < j) ∧ v = tau y (j - 1) j := by
  have hA' := hA
  obtain ⟨hn, hy, _, hj1, hjk, hkn, hev⟩ := hA'
  have key : ∀ i, 1 ≤ i → i < j →
      (linv N (tau y i j) = linv N y + 1 ↔ FreeIn y i j) :=
    fun i h1 h2 => hF.1 y hy i j h1 h2 (by omega) (by rw [hev]; exact hjk)
  unfold phiMinus
  rw [List.mem_dedup, List.mem_filter, List.mem_map]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hl⟩
    rw [mem_idx_lt] at hi
    have hf := (key i hi.1 hi.2.2).1 hl
    have h := (freeIn_iff hw hA i).1 hf
    refine ⟨⟨h.1, h.2.1⟩, ?_⟩
    rw [h.2.2]
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    have hf := (freeIn_iff hw hA (j - 1)).2 ⟨h1, h2, rfl⟩
    refine ⟨⟨j - 1, ?_, rfl⟩, (key (j - 1) (by omega) (by omega)).2 hf⟩
    rw [mem_idx_lt]
    omega

theorem linv_minus {n N c : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hw : WForm n N c y) (hA : Admissible n N y j k)
    (h1 : c < j ∧ j ≤ n - c ∧ k = j) (h2 : c + 1 < j) :
    linv N (tau y (j - 1) j) = linv N y + 1 := by
  obtain ⟨hn, hy, _, hj1, hjk, hkn, hev⟩ := hA
  have hA' : Admissible n N y j k := ⟨hn, hy, ‹_›, hj1, hjk, hkn, hev⟩
  have hf := (freeIn_iff hw hA' (j - 1)).2 ⟨h1, h2, rfl⟩
  exact (hF.1 y hy (j - 1) j (by omega) (by omega) (by omega)
    (by rw [hev]; exact hjk)).2 hf

theorem linv_plus {n N c : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hw : WForm n N c y) (hA : Admissible n N y j k) :
    linv N (tau y k (if k < n - c then k + 1 else n + 1)) = linv N y + 1 := by
  have hek := adm_ev_k hA
  obtain ⟨hn, hy, _, hj1, hjk, hkn, hev⟩ := hA
  have hA' : Admissible n N y j k := ⟨hn, hy, ‹_›, hj1, hjk, hkn, hev⟩
  have hfo := (freeOut_iff hw hA' (if k < n - c then k + 1 else n + 1)).2 rfl
  have hlt : k < (if k < n - c then k + 1 else n + 1) := by
    split_ifs <;> omega
  have hle : (if k < n - c then k + 1 else n + 1) ≤ N := by
    split_ifs <;> omega
  exact (hF.2 y hy k _ (by omega) hlt hle (by omega)).2 hfo

theorem mem_phiPlus {n N c : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hw : WForm n N c y) (hA : Admissible n N y j k) (v : Inv) :
    v ∈ phiPlus N y k ↔ v = tau y k (if k < n - c then k + 1 else n + 1) := by
  have hek := adm_ev_k hA
  have hlin := linv_plus hF hw hA
  have hA' := hA
  obtain ⟨hn, hy, _, hj1, hjk, hkn, hev⟩ := hA'
  unfold phiPlus
  rw [List.mem_dedup, List.mem_filter, List.mem_map]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hl2⟩
    rw [mem_idx_gt] at hl
    have hf := (hF.2 y hy k l (by omega) hl.2.2 hl.2.1 (by omega)).1 hl2
    rw [(freeOut_iff hw hA l).1 hf]
  · rintro rfl
    refine ⟨⟨(if k < n - c then k + 1 else n + 1), ?_, rfl⟩, hlin⟩
    rw [mem_idx_gt]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

#print axioms mem_phiMinus
#print axioms mem_phiPlus
#print axioms linv_minus
#print axioms linv_plus

end IG
