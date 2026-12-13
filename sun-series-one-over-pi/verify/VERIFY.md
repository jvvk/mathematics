# Independent verification of Codex's proof (Claude, 2026-12-13)

Verdict: VERIFIED (computer-assisted proof; every certificate rechecked by independent code or by hand).

| Step | Claim | Independent check | Result |
|---|---|---|---|
| PDE | P, Q annihilate G | v1: exact coefficients, all j,l < 40 | pass |
| Curves | each curve passes through Sun's (x,t) | v1: exact algebraic roots | pass (all 4) |
| (A),(B) | weight relation and symmetric-square ODE on each curve | v3: own double-series composition to order 34, b rebuilt from the Schwarzian definition; plus read Codex's verify.py, shipped as certificate.py (connection-matrix elimination, rerun: identical output) | pass (all 4) |
| Schwarzian | {log q, R} = S_M(R), M = 30, 10 | v4 (own PARI): E = 0 to q^248, q^252 vs valence bounds 144, 44; weight-8 argument and elliptic points of Gamma0(10) checked by hand | pass |
| Modular eqs | Phi(R(q),R(q^n)) = 0, n = 2,7,5 (M=30), 5 (M=10) | v4: zero to q^1244..1292 vs polar bounds 128..1024; symmetric; diagonal factors match | pass |
| Involutions | T fixes tau0 and R(T tau) = R(tau/n-type) | by hand: W = Atkin-Lehner W_15 permutes eta_d, E30 invariant; v6: numerics at two fixed test points (1e-39) | pass |
| Y'' | implicit second derivative at the diagonal root | v4: agrees with Codex to ~37 digits | pass |
| 1/pi step | Y''(DR)^2 = 2D^2R - DR/(pi y); Lg = Kg + m0/(2 pi y w) | re-derived by hand | pass |
| Branch | R(tau0) = X(z0), root unique in range, bounds | v6 (40-digit working precision, values at z0 only), v8 bounds and root ranges | pass |
| End to end | (C) at z0 and alpha h + beta g = Sun's RHS | v6 (cases 3, 4) and v6b (cases 1, 2): 25 digits, Sun's ordered sums | pass (all 4) |

Scripts and outputs: exploration/v1..v8 (*.py, *.gp, *.out); v6_numeric.out is invalid for cases 1 and 2, replaced by v6b (see exploration/README.md). Race re-check 2026-12-13, recorded in the author's work folder (not part of this release): Au 2612.17278 is unrelated; Left to Solve: no proof.
