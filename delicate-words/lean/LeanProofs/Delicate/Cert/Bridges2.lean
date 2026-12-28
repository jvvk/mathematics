import DelicateCompute
/-! Compiled check of the bridge estimate, part 3 of 4. -/
namespace DelicateCompute
theorem bridges_ok_2 : bridgesOk 24 2000 1000 = true := by native_decide
end DelicateCompute
