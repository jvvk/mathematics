import DelicateCompute
/-! Compiled check of the bridge estimate, part 2 of 4. -/
namespace DelicateCompute
theorem bridges_ok_1 : bridgesOk 24 1000 1000 = true := by native_decide
end DelicateCompute
