import Mathlib
import LeanProofs.InvolutionGrothendieck.IGGenerators
import LeanProofs.InvolutionGrothendieck.IGInterior
import LeanProofs.InvolutionGrothendieck.IGArcMove
import LeanProofs.InvolutionGrothendieck.IGRankMoves

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem list_eq_singleton_of_mem_iff {α : Type*} (l : List α) (g : α) (hnd : l.Nodup)
    (h : ∀ v, v ∈ l ↔ v = g) : l = [g] := by
  cases l with
  | nil => exact absurd ((h g).2 rfl) (by simp)
  | cons a t =>
    have ha : a = g := (h a).1 (by simp)
    cases t with
    | nil => rw [ha]
    | cons b t =>
      have hb : b = g := (h b).1 (by simp)
      have : a ≠ b := by
        intro hab
        rw [List.nodup_cons] at hnd
        exact hnd.1 (by simp [hab])
      exact absurd (ha.trans hb.symm) this

theorem phiMinus_interior {n N : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hA : Admissible n N y j k) (hI : Interior n j k y) (hjk : j < k) :
    phiMinus N y j = [] := by
  obtain ⟨hn, hy, hfix, hj1, hjk', hkn, hev⟩ := hA
  rw [List.eq_nil_iff_forall_not_mem]
  intro v hv
  unfold phiMinus at hv
  rw [List.mem_dedup, List.mem_filter, List.mem_map] at hv
  simp only [beq_iff_eq] at hv
  obtain ⟨⟨i, hi, rfl⟩, hl⟩ := hv
  rw [mem_idx_lt] at hi
  have hf := (hF.1 y hy i j hi.1 hi.2.2 (by omega) (by omega)).1 hl
  have h1 := hI.1 i hi.1 hi.2.2
  have h3 := hf.2.2.1
  omega

theorem mem_phiPlus_interior {n N : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hA : Admissible n N y j k) (hI : Interior n j k y) (hjk : j < k) (v : Inv) :
    v ∈ phiPlus N y k ↔ v = tau y k (n + 1) := by
  have hek := adm_ev_k hA
  obtain ⟨hn, hy, hfix, hj1, hjk', hkn, hev⟩ := hA
  have e1 := hfix (n + 1) (by omega) (by omega)
  unfold phiPlus
  rw [List.mem_dedup, List.mem_filter, List.mem_map]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hl2⟩
    rw [mem_idx_gt] at hl
    have hf := (hF.2 y hy k l (by omega) hl.2.2 hl.2.1 (by omega)).1 hl2
    obtain ⟨⟨_, _, h3, h4⟩, _⟩ := hf
    have hl' : l = n + 1 := by
      by_cases hln : l ≤ n
      · have := hI.2 l hl.2.2 hln
        omega
      · have el := hfix l (by omega) hl.2.1
        by_contra hne
        apply h4
        refine ⟨n + 1, by omega, by omega, ?_, ?_⟩ <;> omega
    rw [hl']
  · rintro rfl
    have hlin : linv N (tau y k (n + 1)) = linv N y + 1 := by
      refine (hF.2 y hy k (n + 1) (by omega) (by omega) (by omega) (by omega)).2
        ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
      rintro ⟨s, h1, h2, h3, h4⟩
      have := hI.2 s h1 (by omega)
      omega
    refine ⟨⟨n + 1, ?_, rfl⟩, hlin⟩
    rw [mem_idx_gt]
    omega

theorem phiPlus_interior {n N : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hA : Admissible n N y j k) (hI : Interior n j k y) (hjk : j < k) :
    phiPlus N y k = [tau y k (n + 1)] := by
  apply list_eq_singleton_of_mem_iff
  · unfold phiPlus
    exact List.nodup_dedup _
  · exact mem_phiPlus_interior hF hA hI hjk

theorem interior_arc_move {n N : ℕ} {y : Inv} {j k : ℕ}
    (hA : Admissible n N y j k) (hjk : j < k) :
    tau y k (n + 1) ∈ allInvs N ∧
    ev (tau y k (n + 1)) j = n + 1 ∧
    ev (tau y k (n + 1)) (n + 1) = j ∧
    ev (tau y k (n + 1)) k = k ∧
    ∀ i, 1 ≤ i → i ≤ N → i ≠ j → i ≠ k → i ≠ n + 1 →
      ev (tau y k (n + 1)) i = ev y i := by
  have hek := adm_ev_k hA
  obtain ⟨hn, hy, hfix, hj1, hjk', hkn, hev⟩ := hA
  have e1 := hfix (n + 1) (by omega) (by omega)
  rw [arc_tau3 hjk (by omega : k < n + 1) hev hek e1]
  exact arc_core hy hj1 hjk (by omega) (by omega) hev hek e1

theorem interior_arc_crk {n N : ℕ} {y : Inv} {j k : ℕ}
    (hA : Admissible n N y j k) (hjk : j < k) (p q : ℕ) (hp : p ≤ N) :
    crk (tau y k (n + 1)) p q = crk y p q +
      (if (j ≤ p ∧ p < k ∧ k ≤ q ∧ q < n + 1) ∨
          (k ≤ p ∧ p < n + 1 ∧ j ≤ q ∧ q < n + 1) then 1 else 0) := by
  have hek := adm_ev_k hA
  have harc := interior_arc_move hA hjk
  obtain ⟨hn, hy, hfix, hj1, hjk', hkn, hev⟩ := hA
  have e1 := hfix (n + 1) (by omega) (by omega)
  exact bounded_rect_case2 N y (tau y k (n + 1)) hjk (by omega : k < n + 1) hj1
    hev hek e1 harc.2.1 harc.2.2.2.1 harc.2.2.1
    (fun s h1 h2 h3 h4 h5 => harc.2.2.2.2 s h1 h2 h3 h4 h5) p q hp

#print axioms phiMinus_interior
#print axioms phiPlus_interior
#print axioms interior_arc_move
#print axioms interior_arc_crk

end IG
