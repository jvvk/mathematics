import Mathlib
import LeanProofs.InvolutionGrothendieck.IGRanks

open IGF

namespace IG

theorem ev_getElem {z : Inv} {a : ℕ} (h : a - 1 < z.length) : ev z a = z[a - 1] := by
  simp [ev, List.getD_eq_getElem?_getD, h]

theorem ev_pos {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ N) :
    1 ≤ ev y a := by
  have hperm := List.mem_permutations.1 (List.mem_filter.1 hy).1
  have hlen := mem_allInvs_length hy
  have hl : a - 1 < y.length := by omega
  have mem := (hperm.mem_iff).1 (List.getElem_mem hl)
  simp at mem
  obtain ⟨i, hi, he⟩ := mem
  rw [ev_getElem hl]; omega

theorem ev_range {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ N) :
    1 ≤ ev y a ∧ ev y a ≤ N := ⟨ev_pos hy h1 h2, ev_le hy h1 h2⟩

theorem ev_invol {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ N) :
    ev y (ev y a) = a := by
  have hf := (List.mem_filter.1 hy).2
  have h := List.all_eq_true.1 hf (a - 1) (List.mem_range.2 (by omega))
  simp only [decide_eq_true_eq] at h
  have e : a - 1 + 1 = a := by omega
  rw [e] at h
  exact h

theorem ev_inj {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ N) (hb1 : 1 ≤ b) (hb2 : b ≤ N)
    (h : ev y a = ev y b) : a = b := by
  have := ev_invol hy ha1 ha2
  have h2 := ev_invol hy hb1 hb2
  rw [h] at this
  omega

/-- Converse membership criterion. Hypotheses: length N, values in [1,N], involutive on [1,N]. -/
theorem mem_allInvs_of {N : ℕ} {z : Inv} (hlen : z.length = N)
    (hr : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ ev z i ∧ ev z i ≤ N)
    (hi : ∀ i, 1 ≤ i → i ≤ N → ev z (ev z i) = i) : z ∈ allInvs N := by
  unfold allInvs
  rw [List.mem_filter]
  constructor
  · rw [List.mem_permutations]
    have hnd2 : ((List.range N).map (· + 1)).Nodup :=
      List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
    have hnd : z.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro a b hab
      have ha := a.2
      have hb := b.2
      have ea : ev z (a.1 + 1) = z[a.1] := by simp [ev, List.getD_eq_getElem?_getD, ha]
      have eb : ev z (b.1 + 1) = z[b.1] := by simp [ev, List.getD_eq_getElem?_getD, hb]
      have h1 : ev z (a.1 + 1) = ev z (b.1 + 1) := by
        rw [ea, eb]; exact hab
      have h2 := ev_injAux hlen hr hi (by omega) (by omega) (by omega) (by omega) h1
      exact Fin.ext (by omega)
    refine (List.perm_ext_iff_of_nodup hnd hnd2).2 fun a => ?_
    constructor
    · intro mem
      obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 mem
      have e : ev z (i + 1) = z[i] := by simp [ev, List.getD_eq_getElem?_getD, hi']
      have := hr (i + 1) (by omega) (by omega)
      rw [← e]
      exact List.mem_map.2 ⟨ev z (i + 1) - 1, List.mem_range.2 (by omega), by omega⟩
    · intro mem
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 mem
      have hk' := List.mem_range.1 hk
      have := hr (k + 1) (by omega) (by omega)
      have hl : ev z (k + 1) - 1 < z.length := by omega
      have e := ev_getElem hl
      have h3 := hi (k + 1) (by omega) (by omega)
      rw [e] at h3
      rw [← h3]
      exact List.getElem_mem hl
  · exact List.all_eq_true.2 fun i hi' => by
      have := List.mem_range.1 hi'
      exact decide_eq_true (hi (i + 1) (by omega) (by omega))
where
  ev_injAux {N : ℕ} {z : Inv} (_ : z.length = N)
    (_ : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ ev z i ∧ ev z i ≤ N)
    (hi : ∀ i, 1 ≤ i → i ≤ N → ev z (ev z i) = i) {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ N) (hb1 : 1 ≤ b) (hb2 : b ≤ N)
    (h : ev z a = ev z b) : a = b := by
    have h1 := hi a ha1 ha2
    have h2 := hi b hb1 hb2
    rw [h] at h1
    omega

theorem mem_allInvs_iff {N : ℕ} {z : Inv} : z ∈ allInvs N ↔
    z.length = N ∧ (∀ i, 1 ≤ i → i ≤ N → 1 ≤ ev z i ∧ ev z i ≤ N) ∧
      (∀ i, 1 ≤ i → i ≤ N → ev z (ev z i) = i) :=
  ⟨fun h => ⟨mem_allInvs_length h, fun _ h1 h2 => ev_range h h1 h2,
      fun _ h1 h2 => ev_invol h h1 h2⟩,
   fun ⟨a, b, c⟩ => mem_allInvs_of a b c⟩

section Adm

variable {n N : ℕ} {y : Inv} {j k : ℕ}

theorem Adm_range (h : Admissible n N y j k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    1 ≤ ev y i ∧ ev y i ≤ n := by
  obtain ⟨hn, hy, hf, -⟩ := h
  have ⟨a, b⟩ := ev_range hy h1 (by omega)
  refine ⟨a, ?_⟩
  by_contra hc
  have h3 := hf (ev y i) (by omega) b
  have h4 := ev_invol hy h1 (by omega)
  rw [h3] at h4
  omega

theorem Adm_invol (h : Admissible n N y j k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ev y (ev y i) = i :=
  ev_invol h.2.1 h1 (by have := h.1; omega)

theorem Adm_inj (h : Admissible n N y j k) {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ n)
    (hb1 : 1 ≤ b) (hb2 : b ≤ n) (hab : ev y a = ev y b) : a = b :=
  ev_inj h.2.1 ha1 (by have := h.1; omega) hb1 (by have := h.1; omega) hab

theorem Adm_mark_inv (h : Admissible n N y j k) : ev y k = j := by
  have := Adm_invol h h.2.2.2.1 (by have := h.2.2.2.2.2.1; have := h.2.2.2.2.1; omega)
  rw [h.2.2.2.2.2.2] at this
  exact this

end Adm

#print axioms mem_allInvs_iff
#print axioms Adm_range
#print axioms Adm_inj

end IG
