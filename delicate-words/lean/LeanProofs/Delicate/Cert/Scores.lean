import DelicateCompute
/-! Compiled check of the scores and of their sums along walks. -/
namespace DelicateCompute
theorem scores_ok : scoresOk 24 46 = true := by native_decide
end DelicateCompute
