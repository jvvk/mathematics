import LeanProofs.SymplecticBPD.O2

/-!
# Pang's map is an injection into `FD(z)`: the unconditional statements

Hamaker–Weigandt (arXiv:2611.34697), Problem 7.2 in the reduced case; Pang's MPhil Conjecture 5.2.3.

For a reduced symmetric bumpless pipe dream `B` of a fixed-point-free involution `z` (`FBPD n B`, with `B` blank
outside `[n] × [n]`), Pang's map `ψ` repeats the step `∇^fpf` until no off-diagonal blank is left, and records the
cell `(a - r + 1, r)` for each step with pop `a` and first row `x0 = 2r - 1`.

* `psi_total`, `psi_functional`: `ψ(B)` exists and is unique.
* `psi_word`: `ψ(B)` lies in the strict lower triangle, and its column reading word is an fpf-involution word
  for `z`. With Hamaker–Marberg–Pawlowski Thm. 3.12 (cited, not formalised) this says `ψ(B) ∈ FD(z)`.
* `psi_injective`: `ψ` is injective.

Bijectivity onto `FD(z)` then follows from equal finite counts, which are cited (Hamaker–Weigandt 5.4, 5.6, 5.22;
Marberg–Pawlowski 3.12; Hamaker–Marberg–Pawlowski 1.5), not formalised.
-/

namespace SymplecticBPD

variable {n : ℕ}

theorem psi_total {g : Grid} (fb : FBPD n g) (hN : Normal n g) : ∃ D, Psi n g D := by
  obtain ⟨L, hL⟩ := pops_exists (inv n g) g rfl fb hN
  exact ⟨_, L, hL, rfl⟩

theorem psi_functional {g : Grid} {D D' : Finset (ℕ × ℕ)} (h : Psi n g D) (h' : Psi n g D') : D = D' := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨L', hL', rfl⟩ := h'
  rw [pops_unique hL hL']

theorem psi_word {g : Grid} {D : Finset (ℕ × ℕ)} (fb : FBPD n g) (hN : Normal n g) (h : Psi n g D) :
    StrictLower n D ∧ ∃ word, ReadingWord D (colOrder n) word ∧ FPFWord n (w n g) word := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨h1, -, h3, h4⟩ := p2 o2 hL fb hN
  exact ⟨h1, _, h3, h4⟩

theorem psi_injective {g g' : Grid} {D : Finset (ℕ × ℕ)} (fb : FBPD n g) (fb' : FBPD n g')
    (hN : Normal n g) (hN' : Normal n g') (h : Psi n g D) (h' : Psi n g' D) : g = g' :=
  psi_inj o2 fb fb' hN hN' h h'

end SymplecticBPD

#print axioms SymplecticBPD.psi_total
#print axioms SymplecticBPD.psi_functional
#print axioms SymplecticBPD.psi_word
#print axioms SymplecticBPD.psi_injective
#print axioms SymplecticBPD.o2
