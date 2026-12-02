# Ledger: Stembridge Q 2.9, two-row slice

L1 (2026-12-02, Claude; exact check n <= 8, search/immanant.py phi_table) For lambda = (a,b), a >= b >= 1, n = a+b:
   phi^lambda(rho) = <m_lambda, p_rho> = [h_lambda] p_rho is nonzero only for rho = (a,b) and rho = (n), because the
   h-expansion of p_rho only uses refinements of rho. Values: a > b: phi(a,b) = ab, phi(n) = -n; a = b: a^2, -n/2.
   Hence phi^{(a,b)}[A] = ab S_{a,b}(A) - n C_n(A) (a > b), where S_{a,b} = sum over permutations of cycle type (a,b)
   of prod a_{i,sigma(i)} and C_n = the same over n-cycles. (Probably implicit in Stembridge 1992; to cite, not claim.)
   Q 2.9 two-row slice <=> on TP_2: ab S_{a,b}(A) >= n C_n(A) (a > b), a^2 S_{a,a} >= (n/2) C_n (a = b, known).
   Hook case b = 1: (n-1) S_{n-1,1} >= n C_n on TP_2 (Dong-Wu-Gao 2026).
L2 (route idea, untested) For an n-cycle with crossing arrows i -> l, k -> j (i < k, j < l), TP_2 gives
   a_{ij} a_{kl} >= a_{il} a_{kj}; uncrossing splits the cycle into two cycles. Need a weighted injection/charging:
   each n-cycle distributes weight n onto (a,b)-type permutations, each receiving at most ab.
Search notes: per(A) normalisation is degenerate (phi/per -> 0 near diagonal); use |phi| weights (search.py).
L3 (2026-12-02, Claude; search/bruhat_flow.py) L2 in its LINEAR form is dead. For TP_2 A, w(s) = prod a_{i s(i)} is
   Bruhat-antitone, so a fractional matching (a,b)-class (mass ab) -> n-cycles above it in Bruhat (mass n) would prove
   the inequality for every Bruhat-antitone weight. Max flow says no such matching exists for ANY two-row type,
   n = 3..7, including the proved hooks and n <= 5 (e.g. n = 3: 321 lies above both 3-cycles; flows 4/6, 20/24,
   78/120, ..., 3952/5040). So any proof must use the multiplicative structure of TP_2 weights (two-permutation
   exchanges w(s)w(t) <= w(s')w(t'), or Schur-complement induction as in the hook proof), not single-term domination.
Search run 2 (archived *_rank1basin): every case converged to ratio ~0 because w = 0 (rank one) gives phi = 0 for every
   two-row lambda. Run 3 fixes sum(w) = T in {1, 4, 16, 64}, exact gradient (0.3 s per case at n = 8), adds n = 9.
L4 (2026-12-02, Codex R1b, codex_route_r1.md + codex_r1/REPORT.md; CHECKED by Claude) Rank <= 2 theorem: for A >= 0 of
   rank <= 2 with nonnegative principal 2x2 minors, ab S_{a,b} >= n C_n. Proof: F = [z_1..z_n](tr((ZA)^a) tr((ZA)^b)
   - tr((ZA)^n)); A = UV (2 columns, U, V >= 0); T = VZU is 2x2; p_a p_b - p_{a+b} = det(T)^b p_{a-b}(T) (eigenvalue
   identity x^a y^b + x^b y^a, checked); det T = sum_{i<j} z_i z_j (a_ii a_jj - a_ij a_ji) >= 0 coefficientwise.
   Claude checked every step by hand. Also gives the exact equality classification on two-level block matrices
   (my "block = equality" note was too broad: equality iff min(k,l) < b or n - max(k,l) < b).
L5 (2026-12-02, Codex R1b; CHECKED by Claude) Computer-assisted THEOREM: phi^{(4,2)}[A] >= 0 for every TP_2 6x6 A, the
   first two-row case beyond n <= 5, hooks and rectangles. A(q)_ij = prod_{k<=i,l<=j}(1+q_kl) (0-based, k,l >= 1) covers
   positive TP_2 up to scaling; G = F / prod (1+q)^{max(0,n-k-l)} has nonnegative coefficients, proved by a tree of
   binomial splits and cancellation leaves ((1+q)^u - (1+q)^v, u >= v). codex_r1/proof_42.json (3,897 nodes, 32,474
   triples). Claude: read the verifier line by line (sound); re-ran it isolated (VERIFIED, 0.3 s); 5 mutants all
   REJECTED (mass+1, dropped triple, swapped pos/neg, dropped child, false root coefficient -(n+1)); root polynomial
   matches own immanant.py at 5 random q to 1e-16. Zeros: density of positive TP_2 (multiply by TP matrices -> I).
   Also exact: (3,2) all 62,177 coefficients positive (re-proves Stembridge n = 5 for this shape).
L6 (Codex, NOT yet checked by Claude) Degrees < b of G vanish and degree b equals [z] s^{a-b} tr((HW)^b) >= 0
   coefficientwise, for all a > b (local theorem near rank one); exact matches for (3,2), (4,2), (4,3), (5,3).
   Conjecture (Codex): G_{a,b} has nonnegative coefficients for all a > b >= 2. (5,2), (4,3) certificate search hit a
   20,000-node cap with no negative coefficient.
L6 now CHECKED (2026-12-02): proof by Fable R2 (checks-route-fable-r2.md s.3: spectral split of Z A(tq) at the rank-one
   point, p_m = x_1^m + t^m tr K^m, H_kl = (z_1+..+z_min)(z_{max+1}+..+z_n)); Claude re-derived each step. Corollary: for
   all a > b >= 1, every coefficient of G_{a,b} of degree <= b is >= 0 (degrees < b vanish). Exact match of the formula
   on 8 shapes (Fable). Meaning: H/s^2 = covariance of up-set indicators under z/s (Chebyshev / 1-D FKG).
   Correction to L5 wording: "62,177 positive" = the nonzero coefficients; many coefficients are zero.
L7 (Fable R2, proof checked by Claude) Path-pair identity: F = sum over (pi, i, j), pi of type (a,b), i in its a-cycle,
   j in its b-cycle, of wt(pi) - wt(pi (i j)); (pi,i,j) -> (pi (i j), offset) is a bijection onto (n-cycle, Z_n).
   Each term = wt(Q1) wt(Q2) (a[e1,s1]a[e2,s2] - a[e1,s2]a[e2,s1]): a signed 2x2 minor; + for parallel, - for crossing.
COMPUTED (Fable, exact int64): coefficients of degree b+1 >= 0 for (3,2),(4,2),(5,2),(6,2),(7,2),(4,3),(5,3),(6,3);
   degree b+2 for (3,2),(4,2),(5,2),(6,2); degree b+3 for (3,2),(5,2). No negative coefficient anywhere.
EXCLUDED (Fable R2, numerical, margins 0.02-1.0): R1 parallel >= crossing for each fixed endpoint pair (S,E); R2 each
   fixed row pair's contribution >= 0 (fails even for the proved hook (4,1)). Positivity is global in L7.
OPEN step everyone stalls on: a mechanism trading crossing path pairs for parallel ones beyond the bottom layer.
   Fable's lead: all-orders version of the L6 expansion (higher FKG / joint cumulants of up-set indicators).
L8 (2026-12-02, Claude R2b/R3; certificate method of L5) Computer-assisted THEOREM: phi^{(4,3)}[A] >= 0 for every TP_2
   7x7 A. cert_r2/proof_43.json (92,181 nodes, 1,474,449 cancellation triples), generated by Codex's generator with
   cap raised; re-verified by the UNMODIFIED round-1 verifier (codex_r1/finite_proof.py) in isolation: VERIFIED (3.9 s);
   4 mutants all REJECTED (mass+1, dropped triple, dropped child, false root coefficient). First n = 7 two-row case.
   (5,2): generator exceeded 300,000 nodes in 5.5 min (no negative coefficient met; the method is incomplete, not refuted).
L9 (2026-12-02, Claude R3) Computer-assisted THEOREM: phi^{(5,2)}[A] >= 0 for every TP_2 7x7 A. cert_r2/proof_52.json
   (230,409 nodes, 3,125,346 triples), generated by finite_proof_alt.py (branch on the variable with FEWEST children
   first; the original most-children-first rule blew 300k nodes). Unmodified round-1 verifier: VERIFIED (20 s);
   4 mutants REJECTED. With L5, L8, hooks (Dong-Wu-Gao), rectangles (Stembridge): Q 2.9 holds for every lambda with
   at most two rows and n <= 7.
L10 (Fable R3, NOT re-derived by Claude; exact checks by Fable: 109 monomials + 50 rational points, 0 mismatches)
   Closed form for the degree-(b+1) layer of G_{a,b}: [z] of four trace words in H, W, a third-order T and mean vectors;
   two words >= 0, two <= 0, same order of size. Value: a formula, NOT a positivity result.
EXCLUDED (Fable R3): "higher FKG / covariance-word" positivity: the pre-extraction bracket has many negative
   z-coefficients; positivity appears only after squarefree extraction. Route via a = b+1 chains brings in 3x3 minors.
Retrospect (3 rounds): every structural route stalls on the same step: trading crossing for parallel path pairs needs
   relations TP_2 does not give term by term. What works is per-n certificates (L5, L8, L9); they scale ~4k -> 92k ->
   230k nodes from n = 6 to 7.
L11 (Fable R4, NOT checked by lead) Theorem A: for every a >= 3, all degree-3 coefficients of G_{a,2} are >= 0 (the
   degree-(b+1) layer, b = 2, all a). Method: L10 formula -> on each "folded gap" cone the coefficient is a polynomial of
   degree <= 7; all mixed forward differences at the cone apex >= 0 (13.2M + 152k + 480 exact checks, cert3.py).
   Depends on L10 (unchecked) and an un-cross-checked Newton transform. Exhaustive sweep (via L10 evaluator): no
   negative degree-3 coefficient for a <= 18. Conjecture P (binomial-basis positivity per cone, every degree) would
   give C for b = 2; each layer is a finite check, but the degree of G grows with a, so this never closes all of G.
EXCLUDED (Codex R4, CHECKED by Claude exactly): naive Schur-complement induction for b = 2. Endpoint Schur complements
   of TP_2 matrices need not be TP_2 ([[1,1,1],[1,2,4],[1,4,9]] -> det -1), and an explicit TP_2 family B (size a+3)
   has complement C with F_{a,2}(C) = -2 a! r^2 u (r-1)(t-1)^2(u-1)(rut-1)^{a-2} < 0 (checked a=3, r,u,t = 2,3,2: -3168).
   A two-pivot recurrence leaves a remainder that can be negative (explicit 5x5 family, r > 2; Codex, not rechecked).
CONJECTURE M (Codex R4) marked form: X_v := 2 sum_{type (a,2), v in the a-cycle} wt - C_n >= 0 for every TP_2 A and
   every vertex v; sum_v X_v = F_{a,2} (a > 2). Proved by Codex certificates at a = 3 (all v, not rechecked) and for
   rank <= 2. Claude: no negative in 300 random TP_2 matrices, a = 3, 4, all v. Stronger and more local than C.
R4b (Fable, harder brief; checks-route-fable-r4b.md): no proof, no counterexample.
EXCLUDED (Fable R4b, numerical, large margins): localisation by the 2-cycle vertex (F_m < 0 almost always); entrywise
   monotonicity and off-diagonal corner sums of E = a_ij dF/da_ij; entrywise path version T[u,v] of Conjecture M
   (negative far corners). Hadamard-power monotonicity is a nonnegative combination of the q-monotonicity statements.
L12 (Fable R4b, hand proofs; Lemma 3 read and checked by Claude: feasible rows form a cone that is the image of a box
   of ratios under a multilinear map, so it lies in the hull of vertex images) Lemma 3 extreme-ray reduction: a negative
   value of any immanant on positive TP_2 forces one at A(q) with no two horizontally or vertically adjacent nonzero q.
   Lemma 1 two-minor form of F_{a,2}; Lemma 2 corner-sum form of q-monotonicity; Lemma 4 path recursion. Not rechecked.
EVIDENCE for Conjecture M: Fable, no negative X_v in ~5,100 random TP_2 matrices at n = 6, 8, 10, 12 (float64, some
   underflow; random sampling only). Trace form: [z]((ZA)^a (p_2(ZA) - (ZA)^2))_vv >= 0.
(6,2) n = 8 certificate: 40-min timeout, inconclusive (method limit, not evidence against).
L13 (2026-12-02, Claude, C pipeline cert_c/) Computer-assisted THEOREMS: phi^{(6,2)} >= 0 and phi^{(5,3)} >= 0 on every TP_2
   8x8 matrix. cert_62.txt (5.56M nodes, 315M triples, 3.0 GB, HEUR 0), cert_53.txt (622k nodes, 98M triples, 1.1 GB,
   HEUR 1). Independent C verifier (verify.c, no shared code with gen.c): VERIFIED both. n = 8 mutants (mass+1 at end,
   truncated flow, false root -(n+1)): REJECTED. Second check with Codex's original Python functions (verify_stream.py):
   running. With hooks and (4,4) rectangle: Q 2.9 holds for every lambda with <= 2 rows and n <= 8 (pending the
   Python check).
L13 update (2026-12-02): Python check (Codex's original functions) VERIFIED both n = 8 certificates; counts match
   (6,2) 5,564,754 nodes / 315,171,336 triples, (5,3) 622,203 / 98,409,920. Q 2.9 holds for every lambda with <= 2
   rows and n <= 8. (3,2) also certified (155 nodes) and checked by both verifiers.
