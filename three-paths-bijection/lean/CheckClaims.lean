import Stanley235
import StanleyExamples
/-! Prints each stated result with its type and axioms. Run: `lake env lean CheckClaims.lean`. -/
#check @KN.bijection
#check @KN.identity
#check @KN.kreweras_niederhausen
#print axioms KN.bijection
#print axioms KN.identity
#print axioms KN.kreweras_niederhausen
