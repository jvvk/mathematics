import Orbit84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem mem_act (g : G n) (A : Sub n) (x : Fin n) : x ∈ act g A ↔ g⁻¹ x ∈ A := by
  simp [act, Finset.mem_map_equiv, Equiv.Perm.inv_def]

@[simp] theorem act_one (A : Sub n) : act 1 A = A := by
  ext x; simp [mem_act]

theorem act_mul (g h : G n) (A : Sub n) : act (g*h) A = act g (act h A) := by
  ext x; simp [mem_act, mul_inv_rev]

@[simp] theorem act_card (g : G n) (A : Sub n) : (act g A).card = A.card := by
  simp [act]

@[simp] theorem act_mem (g : G n) (A : Sub n) (x : Fin n) : g x ∈ act g A ↔ x ∈ A := by
  simp [mem_act]

theorem stable_iff (A : Sub n) (g : G n) : Stable A g ↔ ∀ x, g x ∈ A ↔ x ∈ A := by
  constructor
  · intro h x
    have := act_mem g A x
    rw [h] at this
    exact this
  · intro h
    ext y
    rw [mem_act]
    have := h (g⁻¹ y)
    simpa using this.symm

theorem stab_mul {A : Sub n} {g h : G n} (hg : Stable A g) : Stable A (g*h) ↔ Stable A h := by
  rw [stable_iff] at hg
  rw [stable_iff, stable_iff]
  constructor
  · intro H x
    have := H x
    rw [Perm.mul_apply, hg] at this
    exact this
  · intro H x
    rw [Perm.mul_apply, hg, H]

theorem stab_inv (A : Sub n) (g : G n) : Stable A g⁻¹ ↔ Stable A g := by
  rw [stable_iff, stable_iff]
  constructor
  · intro H x
    have := H (g x)
    simpa using this.symm
  · intro H x
    have := H (g⁻¹ x)
    simpa using this.symm

theorem stab_cg (A : Sub n) (u g : G n) : Stable (act u A) (cg u g) ↔ Stable A g := by
  rw [stable_iff, stable_iff]
  constructor
  · intro H x
    have := H (u x)
    simpa [cg, mem_act] using this
  · intro H x
    have := H (u⁻¹ x)
    simpa [cg, mem_act] using this

theorem act_eq {A : Sub n} {g h : G n} (he : ∀ x ∈ A, g x = h x) : act g A = act h A := by
  ext y
  simp only [act, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (he x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, he x hx⟩

@[simp] theorem mem_sets {A : Sub n} {k : ℕ} : A ∈ sets n k ↔ A.card = k := by
  simp [sets, Finset.mem_powersetCard]

theorem card_sets (n k : ℕ) : (sets n k).card = n.choose k := by
  simp [sets, Finset.card_powersetCard]

end Long
