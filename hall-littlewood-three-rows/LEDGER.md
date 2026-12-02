# Ledger: Bhattacharya conjecture b(t+1,t) >= 0

L1 (2026-12-02, agent R1a; validated against all 17 source checks) Exact data n <= 15: no negative coefficient, all
   unimodal, no internal zeros; log-concavity fails (214 cases). Identity sum_lambda t^{n(lambda)} b(t+1,t) = (1+t)^{n(mu)}.
L2 (cocycle, checked by Claude) b(q,t) = b(r,t) b(q,r) as matrices (b = K(t)^{-1} K(q)).
L3 (Codex R1b, PROOF CHECKED by Claude step by step) THEOREM A4: b_{lambda,mu}(1+u+x, 1+u) in Z>=0[x,u] for all
   lambda, mu (positivity on the cone q >= t >= 1). Proof: generalized raising-operator Q'_a for integer vectors a
   (finite by n(a) - H(kappa) >= 0); adjacent straightening (2) from symmetry of V; iterated (3)/(4) with coefficients
   t, t^{j+1}-t^{j-1}, t^m-t^{m-1} in Z>=0[t-1]; termination by lex increase within [s,r]; Kostant expansion (7) with
   weights (q-t)^{#k} q^{|k|-#k}; duality Q'_mu(q) = sum_lambda b_{lambda mu}(q,t) Q'_lambda(t).
   Strengthens source Thm 1.4/3.4 (b(t+n,n), n integer: u = n-1, x = t). Source states no two-variable form (checked
   arXiv HTML 2026-12-02). Same method as the source: modest on its own.
   COROLLARY: conjecture <=> A3 (b(1+s+t,t) in Z>=0[s,t]) via b(1+s+t,t) = b(1+t,t) b(1+s+t,1+t).
   Caveat (Codex): A4 + positivity of values on 0 <= t <= 1 does NOT give coefficientwise positivity.
COMPUTED (Codex R1b) Leftmost-rise simultaneous straightening at q = t+1 keeps every intermediate weight
   coefficientwise >= 0: 233 columns (all mu, |mu| <= 9; |mu| 10-12 with l(mu) <= 6), 529,014 states, 0 negatives;
   rightmost-rise ordering: 1,966 negatives. Simple injection into existing target terms fails at size 5.
OPEN step: a combinatorial description of the leftmost-order intermediate weights (would prove the conjecture).
R2 (Fable, 2026-12-02; checks-route-fable-r2.md): PARTIAL.
L4 (Fable, CHECKED by Claude) Proposition 2: the conjecture <=> b_{lambda,a}(t+1,t) in Z>=0[t] for EVERY integer
   vector a (Q'_a(q) = sum_lambda b_{lambda,a}(q,t) Q'_lambda(t)). Proof: straighten at level q first (R1b (6) with t->q:
   S_{nu,a}(q), S(1+u) in Z>=0[u], so S(t+1) in Z>=0[t]), then b_{lambda,a} = sum_nu b_{lambda,nu} S_{nu,a}. Data: 1,890
   vectors, 0 negatives. Use: induction hypotheses may range over arbitrary index vectors.
L5 (Fable, machine-checked 150 instances, derivation read not re-derived) mixed exchange relation
   (z - q w) H^q(z) H^t(w) = (t z - w) H^t(w) H^q(z); its naive iteration is infinite (not a route as is).
COMPUTED (Fable, own code, n <= 9, 96 columns, 473,179 states): Codex's leftmost-rise data reproduced (0 negatives);
   rightmost: 1,847 negative PARTIAL updates but 0 negative weights at processing time in BOTH orders (C2).
EXCLUDED (Fable): per-term lemmas: H^{t+1}_m Q'_lambda(t) not Q'(t)-positive (first at (1,1,1)); first-row Kostant
   operator D_k not positive. Positivity is a property of whole columns. Also: D_k != h_k^perp at q = t+1.
Next (Fable's list): stage coefficients with a sorted prefix + one-entry bubble step (needs independence of ordered
   H-words); rightmost-rule processed weights (sorted suffix = genuine generalized Q', cleaner); two-row telescoping
   test bed (the single sign is always the -1 in t^{j+1}-t^{j-1}).
R3 Codex (2026-12-02; codex_route_r3.md, codex_r3/): PARTIAL, with a new theorem.
L6 (Codex R3, PROOF CHECKED by Claude line by line) THEOREM (three rows): b_{lambda,mu}(t+1,t) in Z>=0[t] for every
   mu with at most three rows and every lambda (no stability condition). Proof: group the rank-2 Kostant expansion by
   transfer a into row 1 and d out of row 3: weight P(a,d) = sum_v w_{a-v} w_v w_{d-v}, w_0 = w_1 = 1, w_r = q^{r-1};
   Lemma 1: P nondecreasing in each argument (w_{r+1}-w_r = t q^{r-1}); telescoping identities T1/T2 rewrite
   p_A + t p_h + sum (t^{l+1}-t^{l-1}) p_{h-l} and p_h + sum (t^l - t^{l-1}) p_{h-l} as sums of t^r times differences
   of a monotone sequence. Stage 1 straightens the suffix (weights C_a(b,c), formulas (5)/(6) = T1/T2); stage 2
   straightens the first pair once, and every output is a partition because m+a >= m >= j >= c. Final coefficient
   (8)-(10) is again T1/T2 in p_r = P(r,d). Lead checked: grouping, truncation (negative suffix sum => h = 0),
   source accounting in both stages, T1 and T2 by expansion, the termination fact. Also explains C2 for three rows.
   Validated (lead reran three_rows.py): formula = stored charge-statistic data for all 102 three-row columns,
   n <= 15, 9,173 entries, 0 mismatches. Strictly beyond source (e.g. lambda=(6,3), mu=(4,3,2)).
   Obstruction for four rows: inserting the first entry into a sorted 3-suffix can re-invert the suffix.
R3 Fable (2026-12-02; checks-route-fable-r3.md, fable_r3/): PARTIAL.
L7 (Fable, R1 + first-entry block lemma CHECKED by Claude; R2 read, symmetric argument; 0 mismatches on 337+114
   partition pairs and 725 integer-vector instances) Row-removal recursions, sign-free, all q,t, integer vectors:
   R1: lambda_2 < m  => b_{lambda,(m,beta)} = sum_{|j| = lambda_1 - m} w(j) b_{lambda^-, beta - j}
   R2: lambda_k > x  => b_{lambda,(a,x)}   = sum_{|j| = x - lambda_{k+1}} w(j) b_{(lambda_1..lambda_k), a + j}
   w(0)=1, w(c)=(q-t)q^{c-1} (powers of 1+t at q=t+1). Unlike source Prop 4.2 (stability only), R1 drops a row.
   Theorem F: mu_1 > lambda_2 and lambda^- a hook / two-column / row => conjecture holds (e.g. lambda=(4,2),
   mu=(3,1,1,1); CORRECTION 2026-12-02 (Codex referee): this pair IS in the source, Prop 8.4(2) with n=6. Theorem F
   is claimed only as a uniform statement.)
L8 (Fable, proof read, not re-derived) Theorem 1: ordered words H^t_alpha (alpha dominant) are linearly independent;
   stage coefficients = generalized b's (Lemma 2), so sorted-prefix positivity = conjecture in shorter length.
   The sorted-prefix induction carries no new information: CLOSED as a route.
EXCLUDED (Fable R3, counterexamples): mixed words H^t_M Q'_nu(t+1), M >= nu_1, not Q'(t)-positive (M=1, nu=(1,1,1):
   coefficient t^3-1 at Q'_(2,2), hand-checked by Fable); hence the exchange-relation route (direction 2) is dead
   termwise. General cut after row k (k < l-1) FALSE: lambda=(2,2), mu=(1^4).
COROLLARY (lead, from L6 + L7 + L4; to be checked numerically before any claim): L6 and Prop 2 give positivity of
   b_{lambda,a}(t+1,t) for every integer vector a of length <= 3 (straightening preserves length). Then R1 and R2
   give the conjecture for every mu with l(mu) = 4 such that mu_1 > lambda_2 OR lambda_3 > mu_4.
   Remaining four-row obstruction: mu_1 <= lambda_2 and lambda_3 <= mu_4.
R4 Fable (2026-12-02 evening; checks-route-fable-r4.md, fable_r4/): PARTIAL, no formula.
L9 (Fable, lead re-derived by hand via triangularity through nu=(3,2,1)) b(1,0) = K(1): constant term of b(t+1,t) is
   K_{lambda,mu}. b_{(3,3),(2,2,2)}(q,t) = (q-t)(q^2-t). EXCLUDED: cellwise charge-product formulas of the source's hook
   type (Prop N: no G prod_x (q^{c_x}-a_x(t)) at (3,3),(2,2,2); n<=5 all feasible, so minimal). Termwise
   charge/Macdonald-psi interpolation also EXCLUDED (fails n=5, (3,2),(1^5), exhaustive in its class).
L10 (Fable, checked n<=6, lead hand-checked lambda=(1,1)) single column: b_{lambda,(1^n)}(q,t) = q^{C(n,2)} (p;p)_n
   P_lambda(1,p,p^2,...;t), p = 1/q. Probably classical (principal specialisation); not a claim of novelty.
INSIGHT (Fable Obs. T, lead agrees): at t = 0, A3 becomes K(1+s) >= 0 and Kostant straightening becomes the alternating
   Weyl sum. A uniform straightening proof must therefore contain a cancellation proof of Kostka-Foulkes positivity
   at q = 1+s. Suggests borrowing charge/cyclage (Lascoux-Schutzenberger) machinery rather than more sorting.
   Factor pattern: for (3,3),(2,2,2) factors (q-t)(q^2-t) follow charges of standard SUBWORDS, not cells; compatible
   with complementation (source Prop 4.5(3)). Open lead: a subword-wise (charge-cyclage) product rule.
R4 Codex (2026-12-02 night; codex_route_r4.md, codex_r4/): VERDICT PROVED, FULL CONJECTURE.
L11 (Codex; proof read step by step by the lead, every step holds) THEOREM: Q'_a(t+1) is Q'(t)-positive for every integer
   vector a; hence b_{lambda,mu}(t+1,t) in Z>=0[t] for all lambda, mu (and b(1+s+t,t) in Z>=0[s,t]).
   Ingredients: (Lemma 1) h_r^perp Q'_lambda(t) = sum c_{lambda mu} Q'_mu, c = t^{sum C(l'_i-m'_i,2)} prod Gauss, proved by
   inverting the vertical-strip Pieri rule (Macdonald III (3.2)) with the q-binomial theorem; (Lemma 2) C_m := sum_s
   B_{m+s} h_s^perp satisfies C_m Q'_eta = h_{N-m}^perp Q'_{(N,eta)} for large N, so positive for ALL integer m;
   (Lemma 3) at q = t+1, B^q(z) = C^t(z) A(z), A(z)B^q(w) = g(w/z) B^q(w) A(z), g(x) = (1-x)(1-tx)/(1-qx) =
   1 + sum_{j>=2} t(1+t)^{j-2} x^j, giving Q'_{(m,beta)}(t+1) = sum_i prod g_{i_j} C_{m+|i|} Q'_{beta-i}(t+1);
   induction on length. Lead checked: vertex-operator form of Jing's H^t, normal ordering, H^perp(u) = exp(sum u^r d/dp_r),
   (7) commutation, (8) long-row identity, (4) factorisation + Gaussian cancellation + q-binomial vanishing, (10)-(11).
   Numerics: Codex 72,049 entries n<=15 0 mismatches; LEAD INDEPENDENT RECHECK lead_r4/recheck_recursion.py (shares no
   code; only (9), g_j, (12)) vs charge data: 1,818 pairs n<=9, 0 mismatches, 0 negatives; 2 mutants rejected.
   Supersedes L6/L7 for positivity (released three-row paper becomes a special case).
L11 CHECK (Fable cold, 2026-12-02 night; checks-fable-r4-proof.md, fable_r4_check/): CORRECT WITH GAPS, presentational only.
   Every identity re-derived; own vertex-operator code: b(t+1,t) all pairs n<=11 0 mismatches; recursion (12)+(9) alone
   n<=10 0 mismatches; Lemma 1 782 cases; s-version n<=8; mutants detected. Gaps for the paper: cite the vertex-operator
   formula for Q' (Jing / source) with expansion region; replace "suffix-sum vanishing lemma" by the degree argument;
   define w_r in sec. 6; "upper unitriangular" wording. Two independent checks (lead + Fable) now agree: L11 is PROVED.
