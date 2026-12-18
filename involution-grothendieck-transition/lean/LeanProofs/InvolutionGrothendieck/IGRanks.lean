import Mathlib
import LeanProofs.InvolutionGrothendieck.IGCore

open IGF

namespace IG

theorem mem_cells {N : ℕ} {c : ℕ × ℕ} : c ∈ cells N ↔ c.1 ≤ N ∧ c.2 ≤ N := by
  obtain ⟨p, q⟩ := c
  simp [cells, Nat.lt_succ_iff]

theorem leB_iff {N : ℕ} {y x : Inv} :
    leB N y x = true ↔ ∀ p q, p ≤ N → q ≤ N → crk y p q ≤ crk x p q := by
  unfold leB
  simp only [List.all_eq_true, decide_eq_true_eq, mem_cells]
  constructor
  · intro h p q hp hq; exact h (p, q) ⟨hp, hq⟩
  · rintro h ⟨p, q⟩ ⟨hp, hq⟩; exact h p q hp hq

theorem contains_Rset {N : ℕ} {y : Inv} {G : List Inv} (c : ℕ × ℕ) :
    (Rset N y G).contains c = true ↔ c ∈ Rset N y G := by
  first | simp | simp [List.contains]

/-- Membership in the concrete index set: dominance by `crk` plus equality outside `Rset`. -/
theorem mem_Kset {N : ℕ} {y x : Inv} {G : List Inv} :
    x ∈ Kset N y G ↔ x ∈ allInvs N ∧
      (∀ p q, p ≤ N → q ≤ N → crk y p q ≤ crk x p q) ∧
      (∀ p q, p ≤ N → q ≤ N → (p, q) ∉ Rset N y G → crk x p q = crk y p q) := by
  simp only [Kset, List.mem_filter, Bool.and_eq_true, leB_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, contains_Rset, mem_cells]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, h1, fun p q hp hq hn => ?_⟩
    rcases h2 (p, q) ⟨hp, hq⟩ with h | h
    · exact absurd h hn
    · exact h
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, h1, ?_⟩
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    by_cases hn : (p, q) ∈ Rset N y G
    · left; exact hn
    · right; exact h2 p q hp hq hn

theorem mem_KmFin {N : ℕ} {y x : Inv} {j : ℕ} : x ∈ KmFin N y j ↔ x ∈ Kminus N y j := by
  simp [KmFin]

theorem mem_KpFin {N : ℕ} {y x : Inv} {k : ℕ} : x ∈ KpFin N y k ↔ x ∈ Kplus N y k := by
  simp [KpFin]

/-- (R7) order convexity, stated at the level of rank matrices. -/
theorem Kset_convex {N : ℕ} {v u x : Inv} {G : List Inv}
    (hu : u ∈ allInvs N)
    (h1 : ∀ p q, p ≤ N → q ≤ N → crk v p q ≤ crk u p q)
    (h2 : ∀ p q, p ≤ N → q ≤ N → crk u p q ≤ crk x p q)
    (hx : x ∈ Kset N v G) : u ∈ Kset N v G := by
  rw [mem_Kset] at hx ⊢
  obtain ⟨_, _, hx3⟩ := hx
  refine ⟨hu, h1, fun p q hp hq hn => ?_⟩
  have a := h1 p q hp hq
  have b := h2 p q hp hq
  have c := hx3 p q hp hq hn
  omega

theorem crk_succ (z : Inv) (p q : ℕ) :
    crk z (p + 1) q = crk z p q + if q < ev z (p + 1) then 1 else 0 := by
  by_cases h : q < ev z (p + 1) <;>
    simp [crk, List.range_succ, List.filter_append, h]

theorem mem_allInvs_length {N : ℕ} {z : Inv} (hz : z ∈ allInvs N) : z.length = N := by
  have hp := (List.mem_filter.1 hz).1
  have := (List.mem_permutations.1 hp).length_eq
  simpa using this

theorem ev_le {N : ℕ} {z : Inv} (hz : z ∈ allInvs N) {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ N) :
    ev z a ≤ N := by
  have hp := (List.mem_filter.1 hz).1
  have hperm := List.mem_permutations.1 hp
  have hlen := mem_allInvs_length hz
  have hl : a - 1 < z.length := by omega
  have e : ev z a = z[a - 1] := by
    simp [ev, List.getD_eq_getElem?_getD, hl]
  have mem := (hperm.mem_iff).1 (List.getElem_mem hl)
  simp at mem
  obtain ⟨i, hi, he⟩ := mem
  rw [e]; omega

theorem ev_lt_contra {N : ℕ} {z z' : Inv} (hz' : z' ∈ allInvs N)
    (h : ∀ p q, p ≤ N → q ≤ N → crk z p q = crk z' p q)
    {p : ℕ} (hp : p < N) (hlt : ev z (p + 1) < ev z' (p + 1)) : False := by
  have hb := ev_le hz' (a := p + 1) (by omega) (by omega)
  have e1 := h (p + 1) (ev z (p + 1)) (by omega) (by omega)
  have e2 := h p (ev z (p + 1)) (by omega) (by omega)
  rw [crk_succ, crk_succ, if_neg (lt_irrefl _), if_pos hlt] at e1
  omega

/-- Rank matrices determine the involution (all `N`). -/
theorem rank_ext {N : ℕ} {z z' : Inv} (hz : z ∈ allInvs N) (hz' : z' ∈ allInvs N)
    (h : ∀ p q, p ≤ N → q ≤ N → crk z p q = crk z' p q) : z = z' := by
  have l1 := mem_allInvs_length hz
  have l2 := mem_allInvs_length hz'
  have hev : ∀ p, p < N → ev z (p + 1) = ev z' (p + 1) := by
    intro p hp
    rcases lt_trichotomy (ev z (p + 1)) (ev z' (p + 1)) with c | c | c
    · exact (ev_lt_contra hz' h hp c).elim
    · exact c
    · exact (ev_lt_contra hz (fun p q a b => (h p q a b).symm) hp c).elim
  apply List.ext_getElem (by omega)
  intro i hi hi'
  have e1 : ev z (i + 1) = z[i] := by
    simp [ev, List.getD_eq_getElem?_getD, hi]
  have e2 : ev z' (i + 1) = z'[i] := by
    simp [ev, List.getD_eq_getElem?_getD, hi']
  rw [← e1, ← e2]
  exact hev i (by omega)

theorem Rset_nil (N : ℕ) (y : Inv) : Rset N y [] = [] := by
  simp [Rset]

/-- `K(y, ∅) = {y}` for the concrete index set. -/
theorem mem_Kset_nil {N : ℕ} {y x : Inv} (hy : y ∈ allInvs N) :
    x ∈ Kset N y [] ↔ x = y := by
  rw [mem_Kset, Rset_nil]
  constructor
  · rintro ⟨hx, _, h3⟩
    exact rank_ext hx hy (fun p q hp hq => h3 p q hp hq (by simp))
  · rintro rfl
    exact ⟨hy, fun _ _ _ _ => le_refl _, fun _ _ _ _ _ => rfl⟩

end IG
