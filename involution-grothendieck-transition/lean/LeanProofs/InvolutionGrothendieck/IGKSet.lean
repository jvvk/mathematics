import Mathlib
import LeanProofs.InvolutionGrothendieck.IGValid

open IGF

namespace IG

theorem inv_ext {N : ℕ} {z z' : Inv} (hz : z ∈ allInvs N) (hz' : z' ∈ allInvs N)
    (h : ∀ i, 1 ≤ i → i ≤ N → ev z i = ev z' i) : z = z' := by
  have l1 := mem_allInvs_length hz
  have l2 := mem_allInvs_length hz'
  apply List.ext_getElem (by omega)
  intro i hi hi'
  have e1 : ev z (i + 1) = z[i] := by
    simp [ev, List.getD_eq_getElem?_getD, hi]
  have e2 : ev z' (i + 1) = z'[i] := by
    simp [ev, List.getD_eq_getElem?_getD, hi']
  rw [← e1, ← e2]
  exact h (i + 1) (by omega) (by omega)

theorem mem_Rset_single {N : ℕ} {y g : Inv} {G : List Inv} (hG : ∀ v, v ∈ G ↔ v = g)
    (p q : ℕ) :
    (p, q) ∈ Rset N y G ↔ (p ≤ N ∧ q ≤ N) ∧ crk g p q ≠ crk y p q := by
  simp [Rset, hG, mem_cells]

theorem Kset_single_mem {N : ℕ} {y g : Inv} {G : List Inv}
    (hy : y ∈ allInvs N) (hg : g ∈ allInvs N)
    (hG : ∀ v, v ∈ G ↔ v = g)
    (hyg : ∀ p q, p ≤ N → q ≤ N → crk y p q ≤ crk g p q)
    (hgen : ∀ x ∈ allInvs N,
      (∀ p q, p ≤ N → q ≤ N → crk y p q ≤ crk x p q) →
      (∀ p q, p ≤ N → q ≤ N → crk g p q = crk y p q → crk x p q = crk y p q) →
      x = y ∨ x = g)
    (x : Inv) : x ∈ Kset N y G ↔ x = y ∨ x = g := by
  rw [mem_Kset]
  constructor
  · rintro ⟨hx, h1, h3⟩
    refine hgen x hx h1 (fun p q hp hq he => h3 p q hp hq ?_)
    rw [mem_Rset_single hG]
    rintro ⟨_, hne⟩
    exact hne he
  · rintro (rfl | rfl)
    · exact ⟨hy, fun _ _ _ _ => le_refl _, fun _ _ _ _ _ => rfl⟩
    · refine ⟨hg, hyg, fun p q hp hq hn => ?_⟩
      by_contra h
      exact hn ((mem_Rset_single hG p q).2 ⟨⟨hp, hq⟩, h⟩)

theorem Kset_single_toFinset {N : ℕ} {y g : Inv} {G : List Inv}
    (hy : y ∈ allInvs N) (hg : g ∈ allInvs N)
    (hG : ∀ v, v ∈ G ↔ v = g)
    (hyg : ∀ p q, p ≤ N → q ≤ N → crk y p q ≤ crk g p q)
    (hgen : ∀ x ∈ allInvs N,
      (∀ p q, p ≤ N → q ≤ N → crk y p q ≤ crk x p q) →
      (∀ p q, p ≤ N → q ≤ N → crk g p q = crk y p q → crk x p q = crk y p q) →
      x = y ∨ x = g) :
    (Kset N y G).toFinset = {y, g} := by
  ext x
  rw [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
  exact Kset_single_mem hy hg hG hyg hgen x

theorem Kset_nil_toFinset {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) :
    (Kset N y []).toFinset = {y} := by
  ext x
  rw [List.mem_toFinset, Finset.mem_singleton]
  exact mem_Kset_nil hy

#print axioms inv_ext
#print axioms Kset_single_toFinset
#print axioms Kset_nil_toFinset

end IG
