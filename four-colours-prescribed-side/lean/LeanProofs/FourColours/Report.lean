import LeanProofs.FourColours.FourColour
import LeanProofs.FourColours.ThreeColour

/-!
# Exactly four colours for unit-area parallelograms with a prescribed side direction: the formal claims

* Proposition 2 (four colours suffice): `Erdos189Par.FourColour.no_mono_horizontal`, `no_mono_vertical`.
* Theorem 3 (three colours never suffice), from Kneser's theorem as the one hypothesis `KneserOpen`:
  `Erdos189Par.ThreeColour.three_colour`.
-/

#check @Erdos189Par.FourColour.no_mono_horizontal
#check @Erdos189Par.FourColour.no_mono_vertical
#check @Erdos189Par.ThreeColour.three_colour
#print axioms Erdos189Par.FourColour.no_mono_horizontal
#print axioms Erdos189Par.FourColour.no_mono_vertical
#print axioms Erdos189Par.ThreeColour.three_colour
