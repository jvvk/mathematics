import LeanProofs.InvolutionGrothendieck.IGTheorem23

/-! Claims of the paper "A two-sided K-theoretic transition formula for involution Grothendieck polynomials"
checked here (release CheckClaims reads the `#print axioms` lines of this file).

* `IG.theorem_2_3`: Theorem 2.3 with Corollary 5.7 (stability). Hypotheses: `IsInvGroth` (Marberg–Wen Thms 3.3
  and 3.6), `SimpleTransLaw` (MMY (2.16) with Fomin–Kirillov), `FreeLaw` (HMP Cor. 3.17), `RankLaws` (Lemma 4.1(R1)
  with Richardson–Springer and Incitti; the length change of θ at an ascent, Section 3).
* `IG.IsInvGroth.asc`: the ascent case of Lemma 3.1.
* `IG.dChainIdN_of`: the single-arc identities behind Theorem 6.2 (base family). -/

#print axioms IG.theorem_2_3
#print axioms IG.IsInvGroth.asc
#print axioms IG.dChainIdN_of
