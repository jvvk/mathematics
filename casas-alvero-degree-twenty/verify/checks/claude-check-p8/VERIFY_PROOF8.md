# Claude's independent verification of round-3 PROOF8 (multiplicity 8 impossible in degree 20)

> **Errata (fix round 4, 2026-12-13, from Codex fixcheck 3).** A dated working log, kept as written; the manifest and
> archived transcripts govern. `FINDINGS.md r4` (cited below) is not archived: the faulty division identities are
> described in `../codex-route-r4/NOTE_CORE.md` (its opening correction) and in the paper, Section 10.
> `codex-route-r3-ladder/notebook/points.out` (the §7 row) is not archived: the ten tuples are those printed in
> `s7d.out` and listed in the paper.

Started 2026-12-12. Own code in this folder; Codex's scripts not imported (only its printed lists compared).

| PROOF8 section | claim | status | evidence |
|---|---|---|---|
| 1 sieve | 15,471 labels at 5; 119 integral sets at 19; 72 compatible; r-groups 42,12,11,4,2,1; r = min J for r = 8, 9 | VERIFIED | s1.py / s1.out (own enumeration; closed-form D equation cross-checked against direct sum) |
| 1 scaled roots | r=8: 1 - z^11 (11 simple roots, GF(19^10)); r=9: H = 12 + 5z - 17z^11 derived from A8 = 18, A9 = 5; double root 8, splitting degree 7 | VERIFIED | s1b.py (H9 rederived from A_i, roots and multiplicities computed) |
| 1 elimination r = 8, 9 | all 54 sets excluded at first order except 11 'higher' leaves | VERIFIED | s1b.py: own DFS on E mod 19 (monomial-shift build), exact-zero and simple-root identification, 5-adic filter; the 11 leaves coincide exactly with check8.out |
| 1 higher leaves | the 11 leaves fail at order q^(d+1) (or S^(2d+1) at the double root) | VERIFIED | s1c.py: own S = q^(1/2) Hensel lift of all assigned and free witnesses, E tested through S^(2d+2); no branch survives, no label filter needed |
| 2 extra 5-adic restriction | s8 = s9 = 0 impossible | VERIFIED by hand | v(b9) >= b, v(b8) >= a + min(a,b); quadratic term of f/x^8 strictly dominates at the smaller witness |
| 3 scales | d >= t; no roots in (0,t) or (t,d); reduction formula a_i, h, H = h - D z^(p-8), D = 0 iff d > t; j > 8 forces a9 = 0; inner rescaling | VERIFIED by hand | needs A_r unit mod p (checked for p = 19 in s1b; p = 17 pending) |
| 3 unit ideals | D = 0 systems for r = 9, 10, 11, every pivot j, at 17 and 19, have no solution; A_i units at 17 | VERIFIED | s3.py / s3.out (own equations, Singular std) |
| 4 low residues | r = 10: u*H(u) orbits of degree 1,1,1,3,7 (H matches PROOF8); r = 11: 24 prime components (degrees 1 x11, 2 x5, 3,3,5,6,7,7,9,107) | VERIFIED | s4a.py, s4c.py (Singular minAssGTZ) |
| 4 first-order search | r = 10 leaves: index 1 (deg 2) x1, 7 (deg 1) x2, 8 (deg 2) x1, 14 (deg 1) x2 = check8.out exactly. r = 11: index 4 x1, index 9 x5 at deg 1 = check8.out; index 3: 28 leaves (Codex 18), index 9 +1 at degree 2: from my conservative branching of zero residues over {0, W1, W2} at the later pivot | VERIFIED to first order; leaves go to lift stage | s4b.py/.out, s4c.py/.out (107-orbit searched in field GF(19^856): no leaves) |
| 4-5 lifts, r = 10 | 6 leaves (u = 9; residue 1 double: other root via G(z)/(z-1)) | VERIFIED | s5.py, s5b.py: own q-series Newton lift of all witnesses within distance L of J+{19}; E first nonzero at order <= 3 < 9. Validity: system is integer polynomials in (q, Z); 19 = unit * q^(19-r), so a nonzero coefficient below order 19-r contradicts E = 0; a witness at distance k from the next centroid order influences only from q^k on |
| 4-5 lifts, r = 11 pivot 8 | 20 leaves; 18 fall by order <= 4; the two at (u,v) = (1,18) have singular Jacobian | VERIFIED | s5c.py; s5d.py: changed parameter X = Z10 - 18, q unknown: q = c X^2, E first nonzero at X-order 3 or 4 < 16 (all 24 branches) |
| 4-5 lifts, later pivot | 16 leaves (r = 11, x = (0,1,10), H = z^2(1 + 5z + 13z^9), small roots W1 = y8/q, W2) | VERIFIED | s5e.py: G(W1)/W1 via beta_8 = W1*gamma (asserted), W2 from G(z)/(z - W1), X = Z10 - 10: q = c X^2, E first nonzero at X-order 3-5 < 16 (all 152 branches) |
| 6 prime 17 setup | Lucas support {0..3,17..20}; f = x^17 N17 mod 17 | VERIFIED | s6a.py |
| 6 small centroid | only index 15 survives, y9 = 1; c^2 coefficient 3V^2 - 6V + 5 coprime to z(3z - 180 + 177z^9); 16, 17 none | VERIFIED | s6a.py / s6a.out |
| 6 unit centroid rows | counts 10, 2, 1, 0, 0, 0 at indices 2, 10, 11, 15, 16, 17; all have 17 in J; f'(1)/17 values match | VERIFIED | s6a.py |
| 6 two-cluster, r = 8, 9 | all 11 rows excluded, no leaves | VERIFIED | s6b.py / s6b.out; s6b_w.py: r = 9 rows reach only weights 2, 4, so the y^4 / delta tie at weight 8 never arises |
| 6 row I = {12,13,14,16}, d = t | linear form 6(y11 - y15); no mixed quadratic; pure delta quadratic 5 d13^2 (index 2), 0 (index 11); pivot 9 unit ideal; x11 simple at pivots 8 (P'(x11) gives unit ideal) and 11 (P'(1) = 2); pivot 10 nonsimple forces x11 = 0, a10 = -45; diagonals -(y10-y11)^2, 8(y9-y11)^3, (y8-y11)^4 exact; no 5-adic label has s10 = s15 (0/540, 0/45) | VERIFIED | s6c.py, s6d.py (Singular std, radical membership via 1 - T g) |
| 6 row, d > t | D = 0: pivots 9, 11 unit ideal; pivot 10 gives x11 = -3, a10 = 8 != 0; pivot 8 reduced basis {x9, x11, x10^2 + 6}, H(0) = 12 != 0; hence d >= 1/2 (checked by hand from the weights) | VERIFIED | s6c.py |
| 6 row, d >= 1/2 | h12, h13 closed form = recursion; h12 vector at alpha divisible by 17, /17 = (0, 16); derivative (12a, 11a); h13 (6a+7, 8a+3); det 10a + 7; beta = 12; q/17 = 8a + 3; E0/17 = 12; f'(1)/17 = 6; quartic roots +-1, +-a; ten residues 12 - i - 6(8a+3)z all nonzero | VERIFIED | s6e.py / s6e.out (exact arithmetic in Z[a]/(a^2+6), then GF(17^2)) |
| §7 d=t, pivots 11/10/9 (Singular std, s7b.out) | 11: unit ideal; 10: x11^3 in I so x11=0; 9: unit ideal | VERIFIED |
| §7 d=t, pivot 8 (msolve F4 s7c.py -> p8.msout; enumeration s7d.py -> s7d.out) | msolve: eliminating polynomial of degree 10, splits into 10 distinct linear factors over F19, so exactly 10 solutions over the algebraic closure, all F19-rational. Enumeration over F19^4 finds exactly 10 points, identical to the ten tuples in codex-route-r3-ladder/notebook/points.out (one with x10=0, two with x10=11). Singular std timed out at 1500 s; msolve finished in minutes. | VERIFIED |
| §7 d>t, D=0 at pivot 8 (s7e.py -> s7e.out) | x11(x11+1), x10+x11, x9+3x11 all in I (N=1); H = 1-z^4 at x11=0 and H = -(z+1)(z-4)(z-3)(z-1) at x11=-1, as PROOF8 states | VERIFIED |
| §7 d>t deep table (s7f.py -> s7f.out), rebuilt from the §5 recursion and the §7 equation, not from deep19 | all 25 residue pairs have invertible reduced Jacobian (det 1 or 16 mod 19); exactly (4,0) and (-1,4) give E = 0 mod 19^2; E/19^2 = 6 and 12 mod 19; the lifted U, W, q mod 19^3 equal PROOF8 table entries (3,-1,0)+19(8,9,3)+361(11,7,18 or 7) | VERIFIED |
| §7 d=t, the ten tuples (s7g.py, s7h.py -> s7h.out), own power-series solver in F19[[q]] mod q^7 from the §3/§5 definitions | all residues are simple roots of zH; (1,0,1,0) excluded by y10 != 0 (b10 = -1 at 5, PROOF8 §1); six tuples plus (18,1,17,1): invertible G-Jacobian, E has nonzero q^2 coefficient; (11,11,11,3) and (11,11,11,9): G-Jacobian singular, replacing G at the class of x11 by E/q gives invertible Jacobian (det 14, 10) and the dropped G has nonzero q^2 coefficient | VERIFIED |
| Coverage of the 18 sets (PROOF8 §2 table) | lists 0,1,5,6,7,8,13,14 / 3,4,9 / 2,10,11,15,16,17 / 12 are disjoint with union 0..17 | VERIFIED |

**Verdict 2026-12-12: PROOF8 VERIFIED (M <= 7 in degree 20).** The §7 prime-field step was checked on the whole pivot-8 system with msolve, so it does not depend on the division identities Codex found faulty (FINDINGS.md r4).
