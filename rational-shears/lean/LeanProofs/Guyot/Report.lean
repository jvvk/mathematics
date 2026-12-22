import LeanProofs.Guyot.Three
import LeanProofs.Guyot.Divisor
import LeanProofs.Guyot.Diagonal

/-! Claims of "Rational shears that do not generate a free semigroup" (Guyot's question) checked
here. `NotCode t`: two distinct nonempty words in `A = [[1, t], [0, 1]]` and `B = [[1, 0], [t, 1]]`
have the same product.

* `Guyot.notCode_of_diag`, `Guyot.notCode_of_offdiag`: the two kinds of symmetric relation (Section 2;
  Smilga, Definition 4 and Proposition 5).
* `Guyot.notCode_scale`: scaling (Lemma 1).
* `Guyot.notCode_three`, `Guyot.notCode_four`: the three- and four-run criteria, equation (4)
  (Brenner-Charnow (5.1)).
* `Guyot.divisor_test`: Lemma 3, with `q > 1` made explicit.
* `Guyot.prop_sq`: Proposition 4. `Guyot.cor_many`: Corollary 5.
* `Guyot.theorem_A`: Theorem A, numerator `3`, every `q > 3` prime to `3`.
* `Guyot.theorem_D`: Theorem D, `λ = (q - 1) / q`, `q ≥ 7` prime, at most four runs.

Not formalised: Theorem B (finite certificates, checked by the mutation-tested Python harness in
`verify/`) and Theorem C (analytic). -/

#print axioms Guyot.notCode_of_diag
#print axioms Guyot.notCode_of_offdiag
#print axioms Guyot.notCode_scale
#print axioms Guyot.notCode_three
#print axioms Guyot.notCode_four
#print axioms Guyot.divisor_test
#print axioms Guyot.prop_sq
#print axioms Guyot.cor_many
#print axioms Guyot.theorem_A
#print axioms Guyot.theorem_D
