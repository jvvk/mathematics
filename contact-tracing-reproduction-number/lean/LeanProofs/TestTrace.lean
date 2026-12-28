import LeanProofs.TestTrace.Repro
import LeanProofs.TestTrace.Main

/-!
# Testing and contact tracing in the early phase of an SIR epidemic

Main results, for infection rate `β > 0`, recovery rate `γ ≥ 0`, diagnosis rate `δ > 0` and tracing
probability `p`:

* `exists_chain`, `IsChain.mean_count`, `IsChain.mean_diagnose`, `IsChain.rInd`: the individual
  reproduction number of the component process is `2β/(βp+γ+δ+√((βp+γ+δ)²-4βpγ))`.
* `rInd_strictAnti_p`, `rInd_strictAnti_δ`, `rInd_strictAnti_fraction`: it is strictly decreasing in
  the tracing probability, in the testing rate, and in the testing fraction.
* `IsChain.meanJumps`, `corrected_eq`, `printedR_not_antitone`: formula (8) of Zhang and Britton
  (2022) as printed gives a function that is not monotone; the denominator `βp+γ+δ` repairs it.
* `forward_zero`, `forward_succ`, `prob_zero_right`: the size probabilities solve the forward
  equations of the component process.
* `existsUnique_growthRate`, `IsGrowthRate.eulerLotka`, `IsGrowthRate.compare`: the growth rate
  exists, and the growth-phase average is larger than, equal to or smaller than `R_ind`
  according to whether the epidemic grows, is critical or declines.
* `growth_phase_strictAnti`, `rStar_lt_one`: on `[0, p_c]` the growth rate, the survival curve of a
  typical case and the growth-phase reproduction number are strictly decreasing in `p`; beyond `p_c`
  the number is below one.

Not formalised: that averages over a surviving epidemic converge to the ratio `survive` (Nerman's
theorem), and the passage from the epidemic to the component process.
-/
