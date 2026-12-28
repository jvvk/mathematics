import DelicateCompute
/-! Compiled check of the walks of length 100 between two states, part 3 of 4. -/
namespace DelicateCompute
theorem columns_ok_2 : columnsOk 13 5000 2500 = true := by native_decide
end DelicateCompute
