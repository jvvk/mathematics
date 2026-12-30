import Mathlib

/-!
# Counting subspaces of a finite vector space

`card_subspaces_mul`: over a finite field with `q` elements, in a space of dimension `n`, the number of
`k`-dimensional subspaces times `∏_{i<k} (q^k - q^i)` equals `∏_{i<k} (q^n - q^i)`. Proof: send a linearly
independent `k`-tuple to its span; the fibre over `W` is the set of linearly independent `k`-tuples of `W`, counted by
Mathlib's `card_linearIndependent` in `W` and in the whole space.
-/

namespace QMiddleLevels

open Module Submodule

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- The linearly independent `k`-tuples spanning a `k`-dimensional `W` are the independent `k`-tuples of `W`. -/
def fibreEquiv {k : ℕ} (W : Submodule K V) (hW : finrank K W = k) :
    {s : {s : Fin k → V // LinearIndependent K s} // span K (Set.range s.1) = W} ≃
      {t : Fin k → W // LinearIndependent K t} where
  toFun s := ⟨fun j => ⟨s.1.1 j, (s.2.le (subset_span (Set.mem_range_self j)))⟩,
    LinearIndependent.of_comp W.subtype (by simpa [Function.comp_def] using s.1.2)⟩
  invFun t := ⟨⟨W.subtype ∘ t.1, t.2.map' W.subtype (ker_subtype W)⟩, by
    rw [Set.range_comp, ← map_span,
      t.2.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hW]), Submodule.map_top, range_subtype]⟩
  left_inv s := by ext; rfl
  right_inv t := by ext; rfl

/-- Number of `k`-dimensional subspaces, times the number of ordered bases of one, is the number of independent
`k`-tuples. -/
theorem card_subspaces_mul {k : ℕ} (hk : k ≤ finrank K V) :
    Nat.card {W : Submodule K V // finrank K W = k} * ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.val) =
      ∏ i : Fin k, (Fintype.card K ^ finrank K V - Fintype.card K ^ i.val) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let A := {s : Fin k → V // LinearIndependent K s}
  let f : A → {W : Submodule K V // finrank K W = k} := fun s =>
    ⟨span K (Set.range s.1), by rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩
  have hfib : ∀ W : {W : Submodule K V // finrank K W = k},
      Nat.card {s : A // f s = W} = ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.val) := by
    intro W
    have e1 : {s : A // f s = W} ≃ {s : A // span K (Set.range s.1) = W.1} :=
      Equiv.subtypeEquivRight (fun s => by simp [f, Subtype.ext_iff])
    rw [Nat.card_congr (e1.trans (fibreEquiv W.1 W.2)), card_linearIndependent (by rw [W.2]), W.2]
  rw [← card_linearIndependent hk, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

end QMiddleLevels
