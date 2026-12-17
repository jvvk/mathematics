import TuzaMain
/-! Prints each stated result with its type and axioms. Run: `lake env lean CheckClaims.lean`. -/
open TC
#check @TC.tuza_main
#check @TC.tuza_four
#print axioms TC.tuza_main
#print axioms TC.tuza_four
