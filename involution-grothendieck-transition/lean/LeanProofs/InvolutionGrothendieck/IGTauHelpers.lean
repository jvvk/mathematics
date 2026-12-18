import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTauOff

set_option maxHeartbeats 8000000

open IGF

namespace IG

/-- Generic criterion: updating an involution along a partial involutive pairing supported
on a y-closed list `L` stays in `allInvs N`. -/
theorem tv_upd_mem {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) (L : List ℕ)
    (ps : List (ℕ × ℕ))
    (hLr : ∀ x ∈ L, 1 ≤ x ∧ x ≤ N) (hLc : ∀ x ∈ L, ev y x ∈ L)
    (hkey : ∀ x v, lk x ps = some v → v ∈ L)
    (hnone : ∀ x, lk x ps = none ↔ x ∉ L)
    (hinv : ∀ x v, lk x ps = some v → lk v ps = some x) :
    upd y ps ∈ allInvs N := by
  have hlen := mem_allInvs_length hy
  have hv : ∀ a, 1 ≤ a → a ≤ N → ev (upd y ps) a
      = (match lk a ps with | some v => v | none => ev y a) :=
    fun a h1 h2 => ev_upd h1 (by rw [hlen]; exact h2)
  apply mem_allInvs_of (by rw [upd_length_eq, hlen])
  · intro a h1 h2
    rw [hv a h1 h2]
    rcases h : lk a ps with _ | v
    · exact ev_range hy h1 h2
    · exact hLr v (hkey a v h)
  · intro a h1 h2
    rw [hv a h1 h2]
    rcases h : lk a ps with _ | v
    · have hc := ev_range hy h1 h2
      have hnot : a ∉ L := (hnone a).1 h
      have hnot' : ev y a ∉ L := fun hm => hnot (by
        have := hLc _ hm
        rwa [ev_invol hy h1 h2] at this)
      have hl : lk (ev y a) ps = none := (hnone _).2 hnot'
      have e : ev (upd y ps) (ev y a) = ev y (ev y a) := by
        simp only [hv (ev y a) hc.1 hc.2, hl]
      exact e.trans (ev_invol hy h1 h2)
    · have hv1 := hLr v (hkey a v h)
      have h' := hinv a v h
      show ev (upd y ps) v = a
      simp only [hv v hv1.1 hv1.2, h']

theorem tv_lk2 {a b : ℕ} (hd : a ≠ b) :
    (∀ x v, lk x [(a, b), (b, a)] = some v → v ∈ [a, b]) ∧
    (∀ x, lk x [(a, b), (b, a)] = none ↔ x ∉ [a, b]) ∧
    (∀ x v, lk x [(a, b), (b, a)] = some v → lk v [(a, b), (b, a)] = some x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x v h
    simp only [lk] at h
    split_ifs at h <;> simp_all
  · intro x
    simp only [lk]
    split_ifs <;> simp_all <;> omega
  · intro x v h
    simp only [lk] at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> omega

theorem tv_lk3 {a b c : ℕ} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (∀ x v, lk x [(a, c), (c, a), (b, b)] = some v → v ∈ [a, b, c]) ∧
    (∀ x, lk x [(a, c), (c, a), (b, b)] = none ↔ x ∉ [a, b, c]) ∧
    (∀ x v, lk x [(a, c), (c, a), (b, b)] = some v →
      lk v [(a, c), (c, a), (b, b)] = some x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x v h
    simp only [lk] at h
    split_ifs at h <;> simp_all
  · intro x
    simp only [lk]
    split_ifs <;> simp_all <;> omega
  · intro x v h
    simp only [lk] at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> omega

theorem tv_lk4 {a b c d : ℕ}
    (hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    (∀ x v, lk x [(a, c), (c, a), (b, d), (d, b)] = some v → v ∈ [a, b, c, d]) ∧
    (∀ x, lk x [(a, c), (c, a), (b, d), (d, b)] = none ↔ x ∉ [a, b, c, d]) ∧
    (∀ x v, lk x [(a, c), (c, a), (b, d), (d, b)] = some v →
      lk v [(a, c), (c, a), (b, d), (d, b)] = some x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x v h
    simp only [lk] at h
    split_ifs at h <;> simp_all
  · intro x
    simp only [lk]
    split_ifs <;> simp_all <;> omega
  · intro x v h
    simp only [lk] at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> omega

theorem tv_lk5 {a b c d : ℕ}
    (hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    (∀ x v, lk x [(a, d), (d, a), (b, b), (c, c)] = some v → v ∈ [a, b, c, d]) ∧
    (∀ x, lk x [(a, d), (d, a), (b, b), (c, c)] = none ↔ x ∉ [a, b, c, d]) ∧
    (∀ x v, lk x [(a, d), (d, a), (b, b), (c, c)] = some v →
      lk v [(a, d), (d, a), (b, b), (c, c)] = some x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x v h
    simp only [lk] at h
    split_ifs at h <;> simp_all
  · intro x
    simp only [lk]
    split_ifs <;> simp_all <;> omega
  · intro x v h
    simp only [lk] at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> omega

theorem tv_lk6 {a b c d : ℕ}
    (hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    (∀ x v, lk x [(a, d), (d, a), (b, c), (c, b)] = some v → v ∈ [a, b, c, d]) ∧
    (∀ x, lk x [(a, d), (d, a), (b, c), (c, b)] = none ↔ x ∉ [a, b, c, d]) ∧
    (∀ x v, lk x [(a, d), (d, a), (b, c), (c, b)] = some v →
      lk v [(a, d), (d, a), (b, c), (c, b)] = some x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x v h
    simp only [lk] at h
    split_ifs at h <;> simp_all
  · intro x
    simp only [lk]
    split_ifs <;> simp_all <;> omega
  · intro x v h
    simp only [lk] at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> omega

theorem tv_mem2 {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) {a b : ℕ} (hnd : [a, b].Nodup)
    (hLr : ∀ x ∈ [a, b], 1 ≤ x ∧ x ≤ N) (hLc : ∀ x ∈ [a, b], ev y x ∈ [a, b]) :
    upd y [(a, b), (b, a)] ∈ allInvs N := by
  have hd : a ≠ b := by simp at hnd; omega
  obtain ⟨h1, h2, h3⟩ := tv_lk2 hd
  exact tv_upd_mem hy _ _ hLr hLc h1 h2 h3

theorem tv_mem3 {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) {a b c : ℕ}
    (hnd : [a, b, c].Nodup)
    (hLr : ∀ x ∈ [a, b, c], 1 ≤ x ∧ x ≤ N) (hLc : ∀ x ∈ [a, b, c], ev y x ∈ [a, b, c]) :
    upd y [(a, c), (c, a), (b, b)] ∈ allInvs N := by
  have hd : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simp at hnd; omega
  obtain ⟨h1, h2, h3⟩ := tv_lk3 hd
  exact tv_upd_mem hy _ _ hLr hLc h1 h2 h3

end IG
