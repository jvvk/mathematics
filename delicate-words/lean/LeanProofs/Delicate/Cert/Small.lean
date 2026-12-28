import DelicateCompute
/-! Compiled checks of the automaton for periods up to 24. -/
namespace DelicateCompute
theorem small_ok : smallOk 24 = true := by native_decide
theorem squares_live_ok : squaresLiveOk 24 = true := by native_decide
theorem squares_sum_ok : squaresSumOk 24 = true := by native_decide
end DelicateCompute
