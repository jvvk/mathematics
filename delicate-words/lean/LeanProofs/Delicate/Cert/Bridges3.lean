import DelicateCompute
/-! Compiled check of the bridge estimate, part 4 of 4. -/
namespace DelicateCompute
theorem bridges_ok_3 : bridgesOk 24 3000 1000 = true := by native_decide
end DelicateCompute
