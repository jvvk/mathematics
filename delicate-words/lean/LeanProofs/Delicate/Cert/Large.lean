import DelicateCompute
/-! Compiled check of the automaton for periods up to 46. -/
namespace DelicateCompute
theorem large_ok : largeOk 46 = true := by native_decide
end DelicateCompute
