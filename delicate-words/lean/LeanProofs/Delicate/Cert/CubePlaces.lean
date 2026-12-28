import DelicateCompute
/-! Compiled check of the automaton for cubes of period up to 23 and of its good places. -/
namespace DelicateCompute
theorem places_ok : placesOk 13 23 = true := by native_decide
end DelicateCompute
