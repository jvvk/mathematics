import DelicateCompute
/-! Compiled check of the walks of length 100 between two states, part 1 of 4. -/
namespace DelicateCompute
theorem columns_ok_0 : columnsOk 13 0 2500 = true := by native_decide
end DelicateCompute
