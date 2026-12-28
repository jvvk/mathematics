import DelicateCompute
/-! Compiled check of the automaton for cubes of period up to 13 and of its growth. -/
namespace DelicateCompute
theorem cube_small_ok : cubeSmallOk 13 = true := by native_decide
end DelicateCompute
