import LeanProofs.Lidbetter.AGL
import LeanProofs.Lidbetter.Fold

/-! Claims of "Optimal Searcher strategies of quadratic support for two hidden objects among
boxes with two search times" checked here (release CheckClaims reads the `#print axioms` lines
of this file).

* `Lidbetter.AGL.no_better`: the optimality criterion (Lemma 3): no mixed Searcher strategy costs
  less than `T - e₃/e₂` against every pair, for any finite set of boxes and any positive times.
* `Lidbetter.AGL.optimal`, `Lidbetter.AGL.expected_eq_value`: Theorem 1, for every finite field with
  `m` elements; the strategy of Section 3 on `6 m (m - 1)` orders.
* `Lidbetter.Fold.three_Nf`: the footrule identity (Lemma 8), summed over all of `ZMod (2m+1)`.
* `Lidbetter.Fold.gap_balance`: the folded rankings are gap balanced.
* `Lidbetter.Fold.optimal`, `Lidbetter.Fold.expected_eq_value`: Theorem 2, for `2m+1` prime and
  `m ≥ 2`; the strategy of Section 4 on `4 m² = n²` orders. -/

#print axioms Lidbetter.AGL.no_better
#print axioms Lidbetter.AGL.optimal
#print axioms Lidbetter.AGL.expected_eq_value
#print axioms Lidbetter.Fold.three_Nf
#print axioms Lidbetter.Fold.gap_balance
#print axioms Lidbetter.Fold.optimal
#print axioms Lidbetter.Fold.expected_eq_value
