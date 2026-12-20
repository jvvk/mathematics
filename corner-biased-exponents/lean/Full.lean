import IntensityLaw
import Reduction
namespace Corner
/-- Both exponents for arbitrary fixed biases in the open unit interval. -/
theorem full (p q : Bias) : Result p q :=
  reduce_to_local (Duration.occupied_law p q) (Duration.intensity_law p q)
#print full
#print axioms full
end Corner
