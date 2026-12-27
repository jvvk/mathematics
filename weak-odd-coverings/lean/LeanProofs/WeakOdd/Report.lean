import LeanProofs.WeakOdd.Main

/-! Statement and axioms of the weak-odd covering theorem. -/

open scoped Classical in
example {V A : Type*} [Finite V] [Fintype A] (s t : A → V) :
    ∃ φ : A → Finset (Fin 2), (∀ a, (φ a).Nonempty) ∧ ∀ v, ∃ i,
      ((∃ a, s a = v) → Odd (Finset.univ.filter fun a ↦ s a = v ∧ i ∈ φ a).card) ∧
      ((∃ a, t a = v) → Odd (Finset.univ.filter fun a ↦ t a = v ∧ i ∈ φ a).card) :=
  WeakOdd.weak_odd_covering s t

#print axioms WeakOdd.weak_odd_covering
