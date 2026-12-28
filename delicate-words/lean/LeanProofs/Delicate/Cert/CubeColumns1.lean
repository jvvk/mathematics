import DelicateCompute
/-! Compiled check of the walks of length 100 between two states, part 2 of 4. -/
namespace DelicateCompute
theorem columns_ok_1 : columnsOk 13 2500 2500 = true := by native_decide
end DelicateCompute
