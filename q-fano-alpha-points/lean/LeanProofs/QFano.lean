import LeanProofs.QFano.Certificate
import LeanProofs.QFano.Involution

/-!
# Binary q-Fano plane: lemmas behind the α-point bounds

Formalised from the Codex route r1 report (q-fano-plane/route-r1-codex/REPORT.md):
- `QFano.no_exactCover_of_certificate`: Lemma 2, integer separating certificates exclude exact covers.
- `QFano.involution_fixSpace`: Lemma 3, a linear involution of a binary q-Fano plane fixes a 4-space pointwise and
  exactly one block inside it.
The exhaustive enumeration of five-star configurations (Theorem 1, at most four α-points) is a computer search and
is not formalised: it is checked by replaying the report's certificate run.
-/

#print axioms QFano.no_exactCover_of_certificate
#print axioms QFano.involution_fixSpace
