# Paper A (right triangles): Claude cold check log

> **30 Dec: box-coverage defect in my harness (not in Codex's work).** Boxes were built as arb(str(mid), str(rad)) from
> 53-bit mpf values printed to 15 digits, so a box could miss its own endpoints by ~1e-16 (18,681 of 40,000 random
> boxes did), leaving uncovered slivers between neighbours; the old (1 + 1e-20) radius factor was far too small.
> Fixed by boxes.ball (exact mpf-to-arb conversion, union, outward 1e-15*max|x| + 1e-40; 0 misses on the same test,
> decimal root endpoints covered), substituted in 18 files (backup: scratchpad paperA_pre_ball_1421). Krawczyk files at
> 40-50 digits (rt2_asym, rt2b_kraw, rt2b_slope, rt3_slope_first) already covered their boxes. Every result below from
> a patched file is **re-run owed** before it counts as CHECKED; all margins are far above 1e-15, so no change in
> outcome is expected, but a certificate needs the cover.
>
> **Re-runs with boxes.ball, 30 Dec (rerun_ball.sh, logs in rerun_logs/), all reproduce the earlier counts, 0 failures:**
> rt2_direct 246; rt2_sharp_rig 246; rt2_lower_aux 219; rt2_poly 107 (73 ok, 32 e>=0 region, 2 mixed, as before);
> rt2_repair 216 + 40; rt2_adjusted 1856 ok + 16 n/a; rt3_slope_aux 91; rt3_orders 360 (controls fail as before);
> rt1_rigorous 850; rt2b_lower 2127 (130 thousandths); rt2b_lower_slope 571 + the straddle box next to k_s
> re-run without the d test (covered by d' < 0, as before): ok; high.md as in 5b. rt3_caps_upper: 0 fails after a depth repair (5c).

Started 30 Dec 2026. Rule: Codex wrote, Claude checks by hand plus own code (no Codex code imported; Codex weight
tables used as data only, each use flagged).

## 0. Common reduction (all rounds) — RE-DERIVED IN FULL, 30 Dec
- Fit test: three normals P, Q, N with P+Q+N = 0; escape iff G(u) >= 1 for all u (re-derived 29 Dec).
- Hull ordering: shortest hull-vertex tour <= any visiting path; noncrossing (2-opt); every prefix and suffix is a
  cyclic block with the current vertex at an end (diagonal step forces a proper crossing: proved).
- V = first vertex whose prefix normal arc reaches pi (exists, 2 <= j <= n-1); fixed end e of the old arc is the
  normal of an earlier-later hull edge; e + pi lies in V's arc. Rotating e to down: earlier block's arc lies in one
  open side. "Reverse if necessary": reversal keeps V and e and swaps the sides (proved; ties |A_m| = pi are
  non-generic and removed by perturbing the net, G is continuous).
- Early angles form a terminal interval ending at pi; prefix without down => only early; with down => all early.
  Same for the right list (suffixes).
- Abel summation with V at 0 gives int G dmu <= M * length. Correct.

## 1. RT1, direct, 0.7 <= k <= 1 — CHECKED, 30 Dec
- Vectors (6) at u = 0, pi derived by hand from the rotations: match.
- Straight regime (k* <= k <= 1): every table entry recomputed symbolically (rt1_straight.py): all match, all >= 0
  on 1 <= x <= 3. q in [0, 1].
- Transition: b(a0) = a0, F(a0) = J/(1+9l^2), J increasing in k (by hand: dJ/dl < 0), so a < a0 < b below k*.
- Circular Case A: vector table re-derived; brute-force all interval sums at k = .70,.72,.75,.78,.784 (rt1_circ.py):
  max norm attained only at the claimed tight sums, excess 1 + O(N^-2) quadrature error (N=120 -> 240: 4x drop).
  W = L identity holds.
- Case B vectors (insertions at angles delta, pi/2 - delta, pi - t + delta) re-derived: match. Permitted intervals
  from the early rules: re-derived.
- Rigorous (Arb ball arithmetic, rt1_rigorous.py, 850 boxes of width 1e-4 on [0.70, k*], bisection where needed):
  root bracket, (7), Case B and Case C all certified, 0 failures. Data from Codex: rows1/rows2 and Case C linear
  weights only.
- Paths: rebuilt from printed formulas, escape by Claude's LP checker (escape.py; its triangle is the mirror of the
  paper's, so "mirror" = paper's direct), margin 0, lengths = formulas at 9 values of k (rt1_paths.py).
- Escape proof: sine-interpolation lemma re-derived; period pi from half-turn symmetry; parallelogram G = max |proj|
  re-derived; (4) certified with Arb on [0.70, 1] (rt1_escape_rig.py, 301 boxes); identities (3) to 2e-16.
- Not checked: reflection strictness section (claims only L < E_both; superseded by later rounds' exact values?).

## Coverage map for Paper A (from the four reports)
Direct: (0,.23321] RT3 | [.23321,.51134] RT4 | [.51134,.5203] RT3 | [.5203,1] RT2 (RT1 overlaps [.564,1/sqrt3], [.7,1]).
Both: (0,.35274] RT3 | [.35274,.38026] RT4 | [.38026,.46822] RT3 | [.46822,.627] RT2 | [.627,.66156] RT3 |
[.66156,.9695] RT4 | [.9695,1] RT3. Since RT1 is checked, RT2 direct is load-bearing only on [.5203,.564] and [1/sqrt3,.7].

## Generic engine (engine.py), 30 Dec
Builds left/right lists from atoms on rotations automatically (side and local angle from the rotation, outward
coordinates, up dropped, down split), certifies angle order on each k-box, enforces early/late threshold rules, and
certifies |S|^2 L^2 < W^2 for every permitted interval in Arb. Validated: reproduces RT1 Cases B, C (pass) and fails
when a required rule is dropped (test_engine_rt1.py). Two bugs found and fixed in my own engine (branch cut at
horizontal left vectors; coincident angles P at t and Q at pi/2+t).

## 2. RT2 direct, [1/sqrt3, 0.7] — CHECKED, 30 Dec
- Value (2) enclosed rigorously via system (1) (rt2_direct.py): equals RT1's value at .7 and (3 sqrt2 - sqrt6)/2 at
  1/sqrt3.
- Eight auxiliary atom cases (weights.json as data; angles and arrays generated by engine, not taken from the report):
  246 boxes of width 5e-4 on [.57735, .7], 0 failures (rt2_direct_aux.json). Negative controls: dropping the left
  rule fails every case; dropping the right rule fails every case that has one.
- Path (two corners, two arcs) rebuilt from the construction: escapes with margin 0, length = (2) at 9 values of k
  through k0 = .6708 (rt2_paths.py).
- Ordinary sharp weights: W = (2) exactly; brute force of every permitted interval (bands discretised, N = 40, 80)
  at 8 values of k across the three right-restriction ranges: max |S| L / W = 1 + O(N^-2), only at the full left sum
  (rt2_sharp_bf.py).
- Ordinary sharp weights RIGOROUS (rt2_sharp_rig.py, engine2 with bands; 246 boxes, 0 failures): all non-tight
  permitted intervals certified with partial-band boxes; tight p&q families by the hand argument (re-derived) plus
  certified U_v_y < s_a, U_v vertical > 0, Z > 0, Z + (U_V')_y < 2 sin(x_min) per right range. Unit-sum identities
  verified to 1e-48 at 7 k (rt2_identities.py); a 1% perturbation of q breaks them at 1e-3. Engine arrays coincide
  with the report's table entry for entry (not used as input). Analytic facts used where balls touch 0 at k0:
  d = min(b, 2t-b) <= t, so band B1Q never passes up and B2Q never passes down (endpoint relaxation, logged), and
  U_v horizontal = sin(t-x)/s >= 0.
- Adjusted case RIGOROUS (rt2_adjusted.py): window where |b-t| < atan .04 is k in [.657,.685] (outside it |b-t| >
  atan .04 certified, so ordinary applies); 1856 (k, lambda) boxes ok, 16 n/a, 0 failures: k >= .652, s_H < .1,
  gain inequality .8(k s_e + c_e - 1)/c_e > 1.02 s_H, masses > 0, non-tight intervals, Q_y < 2 s_a, the adjusted
  norm bound 4c c_b > 1.6 s_b + (4c^2+.64) m (implies the family bound; derived by hand), U_v_y, Z conditions.
  Mass-gain argument re-derived by hand (gain >= Delta(k s_e + c_e - 1)/c_e; loss <= 2 lam (1 - c_H) <= 1.003 s_lam s_H^2).
  Negative control: dropping the lambda-late rule fails where it matters.
- Escape inequalities RIGOROUS (rt2_escape_rig.py, 123 boxes): X > 2y, 0 < a < t, a <= d <= t, b < pi/2 - t, f > 0,
  t + pi/4 test (with F, hence also with A), (X-z)(1+r)/(c sqrt2) > 1, X/s + z/c > 1, X/s > 1, X/c >= 1 where w = 0,
  L < 1.
=> RT2 direct on [1/sqrt3, .7]: CHECKED.


## 3. RT2 direct [.5203, 1/sqrt3] (lower.md) and RT1 near-30 [.564, 1/sqrt3] — CHECKED, 30 Dec
- Engine v2 extended: bands; partial-band boxes; ambiguous adjacent elements merged with hull0(A)+hull0(B) (sound for
  either order); analytic order hints (logged); EARLY/LATE tags. Bug found and fixed in my engine: the "with down,
  include every early element" rule was skipped when only tags were given (made it more permissive, not less; no
  earlier run relied on tags).
- Asymmetric system (1): own Krawczyk proof of a unique root on every k-box (sympy Jacobian, Arb), the 13 strict
  tests, C_k enclosure (rt2_asym.py).
- Auxiliary pairs 0-7 on [.5203, .556] (target C_k) and 0,1,3-7 on [.556, .564] (target V_k): 219 boxes, 0 failures
  (dweights.json as data; rt2_lower_aux.py). Rules-dropped control fails.
- Pair 8 (t late both sides), asymmetric weights with band: 438 boxes on [.5203, .564], 0 failures; tight families by
  hand (left arc of radius 1/c: convexity via c + (beta-alpha)/2 < 1; right: B = k(b-a) and 0 < Z < b keep both
  coordinates inside); identities to 1e-40 (rt2_asym_lower.py).
- Asymmetric path: escape numerically (LP, margin 0, length = C_k at 7 k) and RIGOROUSLY on [.5203, .5586] by fixed-
  triple sinusoids on a rotation partition, tight angles by identities incl. structural ties (bottom edge O,E;
  tangent ends), 384 boxes (rt2_asym_escape.py).
- Polygonal V_k: escape inequalities and t+b ordering certified; standard weights (e <= 0) with tight sums by hand,
  identities to 1e-46, half-sum (a+b)/2 >= t from certified d/dk[(a+b)/2 - t] < 0 and equality at 30 deg; masses
  >= 0; e-straddle box clipped (rt2_poly.py, 107 boxes). Repair (e >= 0, [.556, .5632]) with the split late/early
  test at t - eta: 216 (k, f) boxes; identities to 1e-46; mass gain by hand; delta-late auxiliary (lateweights.json):
  40 boxes (rt2_repair.py).
- Five other pairs on [.564, 1/sqrt3] (near30 rows as data): 134 boxes (near30_others.py). This also closes RT1's
  near-30 section.
- Crossing: C < V below and C > V above the reported bracket (outside a 2e-6 window); sign change confirmed at the
  bracket ends. Uniqueness inside the window not proved; the value there is min(C_k, V_k) regardless.
- Order coverage on every subrange checked against the pair table.
=> RT2 direct is CHECKED on all of [.5203, 1] (with RT1 on [.7, 1]).


## 4. RT2 with reflections [.46822, .627] (both.md) — CHECKED, 30 Dec
- Engine v2 extended to the mirrored system (normals (-1,k), (1,r), N). Mirror image of a test at rotation u is
  the mirrored system at -u (my first attempt used +u and got asymmetric lists; fixed before any run counted).
- Main construction: own Krawczyk enclosure (rt2b_kraw.py; unknowns h, cos a, sin a, cos b, sin b, m, n;
  mean-value form in k with dk kept outside the matrix product, otherwise the enclosure is 20x too wide).
  Sloping construction likewise (rt2b_slope.py; unknowns a, b, h, d from (2) and the two linear tangencies).
- Lists generated by the engine coincide with the report's seven-row table, and left = right exactly.
- Late-both lower bound: masses p at 0, cA at pi+t, density s on t+[a,b], direct and mirrored; down split equally.
  Tight families by hand: full (1,0); from row 2 the closed form 1-2(p+A)+(p+A)^2/s^2 (main; <= 1 iff p+A <= 2s^2)
  or (cos 2t, -sin 2t) (sloping); inside rows 3-4: convexity of |S|^2 along row 3 (needs |S| < 1/c, from
  c+(b-a) < 1 main, c+(b-a)/2 < 1 sloping, nearer endpoint), (cos v, -sin v) on row 4; from row 5 (cos b, -sin b);
  sloping only, from row 6: |S|^2 <= (cos b - A)^2 + sin^2 b (needs 0 < A < 2 cos b; A ~ 2e-5 at .46822 is why the
  range stops there) and row 7 alone Rp+rA < 1. Suffix identities from the engine's own lists to 5.5e-48
  (rt2b_identities.py). All other permitted intervals certified strictly inside the unit disc.
- Early case (WLOG left early by mirror symmetry): capweights.json (main) and the fixed rows of both.md (sloping)
  as DATA; |S| E < W for every permitted interval.
- Controls (rt2b_controls.py): dropping the late rule or the early rule fails at every tested k.
- Paths: both rebuilt from the printed formulas; escape.py: margin 0 for both handednesses, length = E at 13 k
  (rt2b_paths.py, rt2b_paths_slope.py). Rigorous escape by fixed-triple sinusoids on a rotation partition with
  tight angles 0, pi+t, t+[a,b] (identities to 1e-45); shrinking the path by 0.1% breaks the identities (1e-3),
  by 5% fails the certified part.
- Switch k_s (rt2b_switch.py): d(.49649901103) > 0 > d(.49649901105) (matches the report); d' < 0 on [.4964, .497]
  by interval implicit derivative (31 boxes). By hand (re-derived): p+A = 2s^2 with (1) is equivalent to (2), and
  then the sloping solution has d = 0; so g = 2s^2 - p - A > 0 on (k_s, .497] and the main certificate is run there
  without the sign test. The straddle box is covered by both constructions without sign tests.
- Counts (all 0 failures): main lower bound [.497, .627] 2127 boxes (rt2b_lower.py; two processes, merged in
  rt2b_lower_merged.json, every thousandth present); main escape 1301 boxes (rt2b_escape.json); sloping lower bound
  [.46822, .49649901103] 572 boxes (rt2b_lower_slope.json; one box next to k_s re-run without the d test, covered by
  d' < 0); sloping escape 283 boxes; bridge [.49649901103, .497]: main lower 11, main escape 6; straddle box: sloping
  lower 1, escape 14 (rt2b_switch.json).
- Extra hand facts used in the sloping range: row-6 suffixes |S|^2 <= (cos b - A)^2 + sin^2 b, needs 0 < A < 2 cos b;
  p + A = 2s^2 is equation 4 of the sloping system (no box test).
=> RT2 with reflections CHECKED on all of [.46822, .627]. No Codex error found.

## 5. RT3 (round 3) — CHECKED 30 Dec (final rerun: section 15)
### 5a. slope.md, direct [.51134, .5203] — CHECKED
- First branch: own Krawczyk system, 13 unknowns (all sines/cosines as unknowns; rt3_slope_first.py); path length
  rebuilt from O, I, V, T, arc, E equals E = p + cG + s(beta - alpha) to 1e-47. All angle orders and lengths
  certified. Late lower bound (rt3_slope_lower.py, 90 boxes) and rigorous escape (rt3_slope_escape.py, 90 boxes).
  Suffix identities to 1e-48, incl. (C,-S) after the first left entry. Hand: |(L,l) - p(1,r)|^2 - 1 =
  p(p - 2s sin(t+lam))/s^2 (re-derived); right "omit first" (p+A, kp-a) is a strict box test, margin 1.2e-5 at
  .51134 (why the range starts there).
- Upper branch [.52026166, .5203] = the RT2 asymmetric system: rt2_asym certificates, with the left omit-first bound
  replaced by u = p - 2s sin(t+lam) <= 0 (u' < 0 on [.52026, .5203], 20 boxes; u(.52026166) < 0).
- Transition [.52026164, .52026166]: d' < 0 (10 boxes), endpoint signs of d and u, both certificates on the window
  without sign tests, and the upper solution (with d = 0) lies inside the first system's Krawczyk uniqueness box, so
  the zeros of d and u coincide (argument re-derived) (rt3_slope_upper.json).
- Remaining orders: four cases per thousandth (slope.log as DATA), bound .869 (E < .869 certified): 91 boxes, 0
  failures; dropping either rule fails (rt3_slope_aux.py).
### 5b. high.md, both [.9695, 1], E = 3/sqrt(9+k^2) — CHECKED 30 Dec (re-run with boxes.ball)
- Arrays re-derived from the rotated normals (to 1e-48) and match the report.
- Escape (rt3_high_zig.py): hull lemma re-derived (G = sum over generators of max |projection|; minima at projection
  zeros); all zeros certified (310 k-boxes) except u = 0, pi, done exactly by hand (3 + k^2/3; 10/3 >= 3 + k^2/3 iff
  k <= 1). escape.py agrees, length = formula.
- Far case: 303 boxes (order hint t <= pi/2 - t for k <= 1). Small f: 64 boxes; the seven skipped intervals by
  sympy (tight at f = 0, quotient by f certified negative, left 0-4 = right 0-2 in norm, left 2-3 inside
  [0,1] x [-a,a] via y - a = (k - 1/k) + f g, g < 0) (rt3_high_small_hand.py, rt3_high_farsmall.json). z >= 0 by hand.
- Middle f (near.json as DATA, 94 leaves, matching the report): re-running with ball (rt3_high_lower.json). Dependency-free
  bilinear form needed (first version 1% too wide). Controls: dropping the early or late rule fails.
  Leaf (969500,109856,1920,6912) has true margin only 1.3e-4 (E|S|/M = .99987 at a corner, L 1-5): interval boxes
  failed at depth 10 (1,048,576 boxes), since S and M carry independent ~2e-4 widths from h (0 to 1.4e6 across the
  leaf). Own fix (rt3_high_poly.py, not Codex's Bernstein): exact G = (9+k^2)k^2 Mlo^2 - 9|kS|^2 in (lam, mu) with
  rational coefficients, Mlo by the tangent line of sqrt(1+f^2) at the leaf centre with rational c0 <= 1/sqrt(1+f0^2),
  re-centred exactly on each sub-box and bounded by h00 - sum|h_ab|; used only for intervals the box test leaves open,
  after p+h >= 0 and u+W >= 0 are certified. The leaf now passes as one box. G agrees with the engine to the tangent
  loss (1-2% of G). Controls: |S| inflated by 1.001 or 1.0002 is rejected, 1.00005 accepted (true margin 1.3e-4).
- Re-run with boxes.ball, 30 Dec: far 303, small 64, middle 136 boxes (94 leaves), 0 failures (rt3_high_lower.json);
  small-f hand items 80 boxes, 0 failures; escape 310 boxes, 0 failures. Control on the whole middle case: with the
  polynomial claim strengthened to |S| x 1.0002, 32 leaves fail.
### 5d. thin.md — CHECKED 30 Dec (S both (0,.278], D0/D1 direct (0,.23321]; the series D_i is not stated in the paper and was not checked)
- Constructions rebuilt from the geometry (thin_cons.py): tangency/switch angles from the support equalities with the
  stated derivative signs, every straight piece positive, path length summed piece by piece = boxed E to 1e-37
  (S, D0, D1); Codex's root equation used only to define x. Values inside every values.log enclosure (S at
  .05/.1/.2/.278, D0 .05, D1 .1/.2/.232). D0 loses a piece (U arc) just above .0558 (the switch k_f); D1 has no root
  past .23321, where d + H - pi/2 - t ~ 1e-4 (the order condition), matching the stated ranges.
- Tight family proved symbolically (thin_identities.py, own rotation code): the suffix from the after-atom equals
  e_end exactly; differences reduce to 0 or +-F (S: x = F; D right: y = -F) for arbitrary angles once p, j, Z take
  their definitions. Hence every suffix from the main rows is a unit vector at the root.
- Own arguments for the other with-down suffixes: (i) from inside the upward band: chord form, rho sin(u/2) <=
  sin(theta0 + u/2) with theta0 = phi_ms - w_hi, certified by rho <= 1, theta0 >= 0, theta0 + span/2 <= pi/2;
  (ii) from after the after-atom: all later elements have local angle in [pi/2, pi] (certified), so the suffix lies
  coordinatewise between 0 and V' (= e_B - j(s,0) on the D left; e_b - p(q,s^2) else, |V'|^2 = 1 + sp(sp - 2cos(b+t)),
  sp <= 2 cos(b+t) certified). All remaining permitted intervals: strict engine tests.
- Box enclosures: thin_kraw.py (Krawczyk + mean-value derived quantities, branch signs certified); boxes containing 0:
  thin_kraw0.py, regular reformulation (H = d + s eta, A = a + s al, B = b + s be; degenerate equations divided by s or
  s^2 with removability checked by sympy, enclosed by the mean-value / Taylor remainder in k; residual R1 + R2 - k Wr;
  p, j by the divided difference (R1 - R2)/k), and the engine in unit-normal mode (per-normal weights s, c, 1; the
  first elements at local angle t placed by their analytic side). [0, 1e-6] passes for S and D0; unit and natural
  modes agree at k = .1, .03 (same lists, overlapping vectors).
- Escape (thin_escape.py, own): the four rows with a moving point as sympy identities; S needs the extra rows t+v
  (own N') and t-v (own U), dominated by the envelope via (L - N')/s^2 = 2x(1, k), (M - U)/s^2 = (x + kh, h - kx);
  gaps by fixed-triple sinusoids with exact ties; marks u = 0 and pi + t (value 1 in D, 1/c >= 1 in S). Controls: a
  wrong h fails consistency, threshold 1.0001 fails at the rows, a flipped dominance fails.
- D0/D1 switch, CHECKED 30 Dec (thin_switch.py, thin_switch.json), window W = [.0558097, .0558097024]: D0 A - H > 0
  at W_lo, < 0 at W_hi, (A - H)' < 0 on W (implicit dZ/dk); D1 delta(A) = (L - U).n_A + 1 - 1/c < 0 at W_lo, > 0 at
  W_hi, delta' > 0 on W (sympy total derivative); the D0 enclosure on W lies inside the D1 Krawczyk uniqueness ball,
  so the zeros coincide (k_1 = k_f) and on W each k is covered by the valid mode. 16 window boxes per mode pass lower
  bound and escape with only the two branch conditions relaxed (thin_escape.RELAX). Controls: a window ending below
  k_f fails both end signs; without the relaxation D0 fails exactly the straddling box (U span) and D1 fails all 16
  (delta ~ 0 across W, below box resolution), so the sign argument is what carries it.
- Sweep (thin_lower_sweep.py, thin_lower.json): 519 units, 1327 boxes, 0 fails; each box certifies the lower bound,
  escape and Esc = E/q < 2.3 (remaining orders: rt3_orders.py gives W/M > 2.3 on [0, .28)). Esc runs 2.12-2.2783,
  maximum at the k -> 0 limit, margin >= .02. D1 boxes in [W_hi, .0559] relax only the box test delta(A) > 0, which
  thin_switch.py proves there (delta(W_hi) > 0, delta' > 0 on 64 subintervals). One near-order box at .2332 merged
  the MP/LN bands (d radius 7e-4) and is bisected (roles now reports instead of crashing).
- Controls: Esc bound 2.2 fails; the strict engine tests first fail at a 1.3x stronger claim (margins are large; the
  sharp content is symbolic); thin_identities rejects three planted wrong definitions (S p, D0 Z, D1 j); escape
  controls as above.
- Limit: Esc on [0, 1e-16] (regular system, contains k = 0) = 2.27829164144044 +- 3.9e-15 in S and D0, inside Codex's
  2.278291641435 < C < 2.278291641445; the [0, 1e-6] enclosure (width 2e-5) gives Esc = C + O(k), so E = C t + O(t^2).
- Not done: the cubic coefficients D_i (series.py, "first effect of allowing reflections"); needed only if Paper A
  states that claim.
### 5c. caps.md upper extension [.627, .66156] — CHECKED 30 Dec (rt3_caps_upper.py, re-run with boxes.ball)
- Late case and escape: the RT2-both main certificates. Early orders: high.md array with cap3.json (22 leaves,
  matching the report), bound B(k); E < B(k); z = 0 on f = .18432. E<B 673, late 346, escape 346, early 530992
  boxes, beyond 288, 0 fails. Leaf (657240, 0) needed depth > 10 on 9912 boxes near k = .661 (point margins 2.5e-4 to
  1e-3 relative, enclosure 1.2e-3: dependency from the homogeneous masses); a repair stage subdivides each 4 more
  levels: +42225 boxes, all pass.
### 5e. middle.md, modes 0-7 on [.278, .35274] and [.38026, .46821319] — CHECKED 30 Dec
- Constructions rebuilt from the geometry (mid_cons.py, mpmath): length = boxed E to <= 3.6e-34 in all eight modes,
  every check of the text true, Esc max 2.1737 < 2.18; values match Codex's fill.log. Krawczyk enclosures from an own
  sympy system per mode (mid_kraw.py; tangency and switch equalities plus the text's equations; branch signs
  certified; derived quantities by the mean-value form intersected with the direct one).
- Lower bound (mid_lower.py, engine2): masses p > 0, J > 0 (J = 0 is an equation in modes 0, 1), W = q Esc, down >= 0,
  list structure equal to the symbolic proof, chord lemmas A/D on bands next to unit suffixes, the mode 0 J atom by
  |S|^2 = 1 - K(2u - K) (mid_identities.mode0_J_suffix), the quadrant-tail rule, then strict engine tests. Tight
  suffixes (mid_identities.tight) match the text in every mode, each a sympy identity with explicit multipliers.
  Control: the strict tests fail in modes 4-6 at a 1.05x stronger claim and in all modes at 1.1x.
- Escape (mid_escape.py, mid_escape_sym.py): identity rows (one arc support, G = 1 identically) and marks u = 0,
  t + pi/2 (value 1, modes 2-7) proved in sympy, face tangencies proved, gaps by fixed-triple sinusoids with exact
  ties at row ends and marks. Near cuts: at the breakpoint where a degenerate row of the neighbouring mode sits,
  G - 1 equals the text's switch parameter exactly (mid_escape_sym.near_identities: mode 1 at t + pi/2 = e1; mode 3 at
  pi - b = (M - L).n_b minus the equation 'one'; mode 4 at g + t = the Q-at-g excess; mode 6 at pi + d =
  (T - M).n_d - 1 minus sin d times the equation z; each with a rejected 1.01x control). So the near-ties found by
  the sweep are exactly the text's deferred tests. Controls: threshold 1.0001, h + 1e-5, x - 1e-4 all rejected.
- Pieces: every straight piece has certified positive length on every box, and 2 x (pieces + r x arc spans) overlaps
  Esc (mid_escape.pieces). Equality of length and lower bound is the text's structural argument (tight suffixes equal
  the unit tangents on every positive piece, mu on contacts), checked above; an ideal-membership proof of
  length = Esc was tried and is not needed (the difference vanishes only on the solution, to first order).
  Controls: a reversed face and a dropped arc are rejected.
- Sweep (mid_sweep.py, mid_sweep.json): every mode stops TAU = 5e-8 short of each change; 4102 boxes, 0 fails
  (enclosure, lower bound, escape, pieces, Esc < 2.18; remaining orders rt3_orders.py on [.28, .47]). Earlier runs
  without the near cuts failed only inside the change neighbourhoods (stale_prebal/mid_sweep_*.json).
- Changes (mid_switch.py, mid_switch.json, mid_switch_sym.json), k01 = .27827583061, k12 = .28625583002,
  k23 = .34719008840, k45 = .40420692292, k56 = .40668092308, k67 = .46789913118 (each between its two RANGES ends):
  end signs of pA and pB at kL, k* +- 1e-13, kR; pA' < 0 and pB' > 0 on the window (implicit dZ/dk); coincidence by
  sympy: pA = 0 forces a substitution (K = 0; n = u/(w(1+w)); a = b; n = n*(k, g), pA4 being linear in n; j = d and
  cos a = (cos d - qp)/2; d = 2t from pA6 = 2 sin(d/2)(sin(d/2) - k cos(d/2))), after which every mode B equation and
  pB at the mapped point is an explicit combination of the mode A equations (constant multipliers, except 5->6 where
  z = -c^2 (F0 - F1)/(c^2 sin d - q cos d) by (T5 - F).n_d = F0 - F1); the mapped mode A enclosure lies in the mode B
  uniqueness ball, so the zeros coincide. Window boxes (last A box [k* - 1e-9, k* + 1e-13], first B box
  [k* - 1e-13, k* + 1e-9]) pass with only the parameter-decided tests relaxed, each tied to the parameter by a proved
  identity: K rule; piece g of mode 1 = n; near cuts; J mass; spans L, A, M; mode 6 full sum = (1 - pA6, 0)
  (mid_identities.mode6_full_sum); piece zero of mode 7 = 2z; and, mode 2 just above k12, the suffix after the lone J
  atom: S = V - (cJ, 0) with V = (unit suffix) - (part of the next band), |V| <= 1 by the chord lemma and
  V_x >= cJ/2, J >= 0 (an own argument; the text only says the P-down test becomes tight). ALL True.
  Controls (mid_switch_controls.json, 24): without relaxation each straddling box fails, a map perturbed by 1e-6
  leaves the uniqueness ball, a k* 1e-11 low fails the end sign; all rejected.
- Agreement with the text: the deferred pairs of "Finite details and switches" and of the fill section are exactly
  the parameters needed, and the text's claim that nothing else is deferred holds once the near cuts are read as those
  tests. No error found.

## 6. RT4 high.md, both [.66156, .9695] — CHECKED 30-31 Dec; ONE ERROR FOUND, REPAIRED
Spec only (report text, cert.py/local.py read; JSON weights used as DATA). Own code throughout.
- Arrays (rt4_high_arrays.py): engine2-built unit tests reproduce the report's left/right rows and down = R(h+p) at
  three (k, f, g); at f = 0 slot 0 is vertical up (assigned to V), as the text says.
- Upper bounds (rt4_high_paths.py, earlier this session): P on [.661, .714], W at the certified minimiser on
  [.710, .970], Z on [.960, .9695]; 414 boxes, 0 fails; tight events and lengths symbolic.
- Near-equal thresholds, case A (rt4_high_local.py): sympy: slots 1-5 = (1, a), 1-6 = (1, -a), 0-6 = (D, +-dZ0) on
  both sides, mass_t - VM = d bracket/(2L(1+km)), W1, U by difference and sum = solve. Boxes over the report's
  domain (five k rows, its b values): 188003 boxes, 0 fails, with (0,6) and (2,5) by their proved closed forms
  (vector sums lose ~25x) and |S| < M as the test (mass >= VM by the bracket). Controls rejected: M x .995, the .710
  row's b on the .950 row, m ceiling .135.
- Both t late (rt4_high_late.py): engine list = report list; sympy full sum (1,0), suffix 1 norm 1/(2s), suffix 2
  norm 1 (A's quadratic); 119953 k-boxes on [.663, .9695] with 2(p + cA) >= min(P, V(k, .12)). Tight at .663
  (margin 9e-6 over P), which is why [.66156, .663] goes to C. Controls rejected.
- C on [.66156, .663] (rt4_high_C.py): C is the RT2-both cap (same x, w, D, m, n, alpha, beta, root equation,
  C = 2[p + cA + s(beta - alpha)]); rt2b_lower (late only) and rt2b_escape extended: 15 + 15 boxes, 0 fails.
  Switch C = P: C < P on [.66156, .662644564] (84574 boxes), C > P on [.662644565, .663] (69332); the crossing is
  k* = .66264456407695 (40 digits), only 7.7e-11 above the bracket's lower end, so the bracket is right but tight
  (needs h to 1e-14). Control (P x (1 + 1e-7)) fails.
- Early cases A, B, C, E (rt4_high_early.py): cert.py's tree and skips, corner weights as exact rationals, own test
  (multilinear interpolant in monomial form, mean-value form of mass^2 - target^2 |S|^2 per permitted interval,
  own subdivision of the interpolant). Target P (box middle < .71145) or V(k, m0); both >= min(P, W) at every k,
  so either is valid. Final run (31 Dec, exact constants, polarised corner test rt4_bern.py tried first on
  every box, mean-value test as fallback): E 6 boxes, B 40, C 30, A 1795, 0 fails (the earlier counts E 9,
  B 145485, C 107500 came from runs before the polarised test, which accepts much larger boxes). Skipped: the
  inner region of A (certified by rt4_high_local.py) and the strip K >= .960, f <= .012 (rt4_high_smallf.py).
  Fixed on the way: a degenerate box f = g (mode E) failing the test was counted as covered by a neighbour that
  does not exist; it is now tested. Controls (rt4_high_early_ctrl.py): with the claimed bound raised 1% in both
  tests every case fails (E 8, B 8, C 8, A 7 failing boxes); with the true target all pass. Data checks: B v = 0, C u = v = 0, E z = v = 0, z = 0
  at the C cutoff (5 corners), all weights >= 0. My first target rule (V whenever the box reached .71145) failed
  genuinely on [.70075, .714] (V > P below the P = W crossing); cert.py's midpoint rule is the right one.
- Small f near the square (rt4_high_smallf.py, strip Z, [.960, .970] x [0, .012]): the report's formulas, all
  permitted intervals (right unrestricted); 14 intervals touch equality at f = 0, each d = f Q exactly (sympy),
  Q < 0 on boxes; 45 boxes, 0 fails. Control rejected.
- **ERROR in RT4: small f in case C ([.661, .714] x [0, .012]).** The report's table gives, for left slots 1-3,
  S = (1/2, b) + f(Rz, -r - R mu). The x-coefficient is wrong: p = 1/2 + f - h contributes its own f, so
  S_x = 1/2 + f(1 + Rz) (sympy: (S_x - 1/2 - f Rz)/f = 1; the y-coefficient does include p's share, so this is a
  slip, not a convention). With the correct sum |S|^2 - M^2 = +0.61 f + O(f^2) at k = .661 (+0.79 f at .714): the
  measure proves less than P for every f > 0 in the strip. local.mixed passes only because it tests the slipped form.
  Not a failure of the theorem: a repair (Claude) keeps the f = 0 measure and changes only the f-slopes,
  h' = -.03, p' = .09, w' = .09, W1' = -.09, T' = -.09 (first-order LP over the four touching intervals L 1-3,
  L 1-4, L 1-6, R 4-6: margin .03 on all of [.661, .714]); test |S| <= M (h + p + W1), h + p + W1 <= mass:
  59199 boxes, 0 fails, the four touching intervals as d = f Q exactly with Q < 0. Controls (M^2 x .999,
  h slope .5) rejected. Paper A must use the repaired slopes (or another certificate) for this strip.
- Assembly (rt4_high_assembly.py): P' > 0 > W' on [.661, .970], Z' < 0 and W' > Z' on [.710, .970] (459 boxes, W' by
  the envelope theorem on the certified m-interval); P < W at .711452419, P > W at .711452420 (crossing
  .71145241968555, margins 1.3e-10, 5.9e-11), W < Z at .966238253, W > Z at .966238254 (crossing .96623825335784,
  margins 2.1e-11, 3.8e-11; W enclosed by strict convexity in m and a 1e-12 bracket of m*), Z > P at .710.
  Hence min(P, W, Z) = P, W, Z on the stated ranges and min(C, P) = C below .662644564. Controls (brackets shifted
  1e-8) fail.

## 7. RT4 direct.md, direct [.23321, .34695], modes -1..5 — CERTIFIED 30-31 Dec
- Construction rebuilt from the text alone (direct_cons.py; no Codex code imported, Codex's starting guesses only):
  all seven modes solved in mpmath at 14 values of k; every tangency holds, every piece length positive, summed path
  length = boxed q[p + j + J + mu + nu + B - A] to 1e-33; report enclosures at .24 and .31 contain my values.
- Join with RT3: mode -1 equals thin.md D1 (same value to 1e-40 at .2332 and .23321; D1 is CHECKED in 5d).
- Escape (direct_escape_num.py, own support code, direct motions): 40000 rotations + mpmath refinement of the 20
  lowest minima at 18 values of k incl. every bracket start: min G - 1 >= -4e-31 (rounding). Stated angle orders hold
  (equalities C = R, A = B in modes 4, 5 to 1e-30).
- Lower bound, both t late (direct_lower.py, engine2, measure built from the text): total mass = q * answer to 1e-36;
  all permitted intervals with every band cut 40 ways at 12 values of k: max |S| = 1 exactly, attained only on the
  claimed tight suffixes.
- CERTIFICATION (30 Dec, own code):
  - Regular ranges (direct_sweep.py): all of [.23321, .34695] outside the six 1e-7 switch windows, 1536 k-boxes in the final re-run (1597 before it),
    0 fails. Per box: Krawczyk enclosure of the root (direct_kraw.py, own sympy system), every piece / order / mass
    positive, escape (direct_escape.py: identity rows G = 1 by direct_escape_sym, marks, sine interpolation with
    fixed triples, dominance rows), lower bound (direct_lower.py: down split, main runs, up-band chord argument,
    V' bound, strict engine tests), answer < 2.18. Early-t case covered by rt3_orders.py on [0, .47].
  - Symbolic (sympy is_zero): escape rows and marks, all modes (direct_escape_sym.json); corner dominance
    identities for modes 4, 5 and the mode 5 mark from the definitions in generic symbols
    (direct_escape_sym.corner_ids_struct, mode5_mark_struct: True). Tight family (direct_tight_num.py, direct_tight_num.json, 31 Dec): every
    suffix with |S| = 1 at the root, modes -1..5 (96 components): left suffixes equal e_X by the definitions, right
    suffixes equal e_X minus one of the mode's equations (integer multiplier -1); each claimed identity evaluated at
    16 random points off the solution (60 digits): all at most 1.1e-60 (largest 1.033e-60, the working precision); control
    (first multiplier off by one): the componentwise minimum over the 16 points lies between 3.4e-5 and 1.9e-3 (the
    largest control value is 1.0e-2). Grade: random-point identity test, not a symbolic proof (sympy simplification did not
    finish in 1 h).
  - Switches (direct_window.py, direct_window.json, all six ok): Po > 0 > Po and Pn < 0 < Pn at the window ends,
    Po' < 0 and Pn' > 0 on the window (implicit derivative on the enclosure); k* bracketed to 1e-21; the mapped
    outgoing enclosure on the bracket lies in the incoming Krawczyk uniqueness ball (radius 1e-8); outgoing branch
    certified on [b, k*+], incoming on [k*-, b + 1e-7], only the switch quantity and its exact equivalents relaxed:
    switch 0 D+H-W, and the touching orders MCRP|LN (gap = -(D+H-W)) and MCRP|MabP, MabN|MCRN (gap C - b = 2 atan u),
    T-U = u/s; switch 2 e - B = asin z, LQ/LP at pi/2 +- asin z, J = 2z; switch 4 corner tie {K, Y} at phi = C
    (equation (Y - K).n_C = 0). Identification F_n(map) in the span of F_o and Po: switches 0-2 by fitted constant
    multipliers after the exact substitution sigma valid at Po = 0 (direct_switch.identify2; sigma: Aa = W - a, G = R, z = 0; sympy zero; the plain constant fit of identify does not close these rows, 1 Jan), switch 3 by hand multipliers (direct_switch.prove_switch3: F3_3 = -c Po,
    F3_4 = F2_3 + (1/s - s) Po, the rest equal; all True), switches 4, 5: hand multipliers written in direct_switch.prove_switch45 (sigma: v0 = sin(e - C), m = u at
    4; z = sin(e - A), dd = d at 5; re-derived from direct.md), but NOT proved: sympy's zero test on F4_2 (atan nested
    in atan) was killed for memory after 3 h (31 Dec), so switches 4, 5 are graded numerics-only (the paper's "two in
    direct.md"). direct_switch_ident.json (run_all, 1 Jan): 0-2 sigma, 3 fits, 3 hand, ALL True. Numerical companion for all six switches
    (direct_ident_num.py, 31 Dec): 50-digit Newton on (Fo, Po), every incoming equation and Pn at the mapped point
    below 3.1e-40, control at k* + 1e-6 between 2.1e-6 and 5.8e-5, k* inside each bracket.
  - Controls: section 14. Final consistent re-run of the sweep, windows and identifications: section 15.

## 8. RT4 middle.md, direct, t late on both lists [.34695, .4564166], modes 6-11 — CHECKED 31 Dec
- Construction from the text (mid4_cons.py, mpmath): modes 6-11 at 21 values of k; path length = boxed answer to
  1e-33, no bad piece, every stated equivalence and order holds; joins at the switches agree to 1e-15 or better.
- Krawczyk (mid4_kraw.py, own sympy system; sympy and mpmath agree to 1e-36). Escape (mid4_escape.py; identity rows
  and the three marks proved in mid4_escape_sym.json). Lower bound (mid4_lower.py: engine2 lists, s-band lemmas
  |S|^2 - 1 = 2 sin(th/2)[alpha sin(th/2) - gamma cos(th/2)] and 2s[(s - cos phi)(1 - cos th) - sin phi sin th],
  quadrant shrinking after the region, V' at atom ends). Tight family named (mid4_lower_sym, multiplier fits <= 1.7e-14), then
  tested (mid4_tight_num.py, mid4_tight_num.json, 31 Dec, referee finding 10): every claimed identity at 16 random
  points off the solution at 60 digits, 106 components, all at most 8.6e-61; control (first multiplier off by one) above
  1.1e-4 at every point. Grade: random-point identity test, as for direct.md.
  Controls: escape at THRESH 1.01 fails, lower at LHI 1.05-1.2 fails.
- Sweep (mid4_sweep.py): every box outside the 1e-7 windows, modes 6-11 and the mode 5 extension: 0 fails
  (mid4_sweep.json, 31 Dec). Mode 11 now runs to .456416553, where the switch-12 window (ins_switch, started 4e-9
  lower, re-run: ok, covers 48/3) takes over; the last unit was re-run after the (E, E, U2) dominance row (value - 1
  >= 1/s - 1 - |U2 - Em| >= 0 while Po12 <= 0) was added: 72 boxes, 0 fails. The 3e-9 just below the old window
  start needs the switch sign, not the box enclosure, for Po12 <= 0.
- Switch windows (mid4_switch.py, mid4_switch.json): all six ok, 31 Dec. Each relaxed check is tied to the switch
  sign by an exact identity (prove_phi_identities, all True):
  6: Oarc; mark u = D + pi for mode 5 (flag KOnD_ok). 7: SD gap phi = W - (D + F) (mode 6; Po = cos W - cos(D + F),
  D + F in (0, pi) on every box) and phi = 2 atan u (mode 7), order SDN | PaN; incoming ball radius 1e-13 (mapped
  spread 8e-14). 8: mode 7 mark u = X + pi, (V, E', {K0, K}), value - 1 = -Po8 sin(2 atan u) on the root
  (mid4_escape_sym.mode7_mark: residual = s cos(2 atan u) times the equation (V - U2).n_F = 1/s): PROVED 31 Dec in
  generic symbols (mid4_generic_sym.mode7_mark: V, y, F, P, u free; the full-system form was too large for sympy
  and for Wolfram, 1300 s timeout).
  9: x = (C - a)/2, Po = -2 sin((C + a)/2) sin x; Uarc = 2x - dl1, XX gap = dl1 (mode 8) and a - C (mode 9),
  U-V = l = u1/s, BV-K = u1, C-X1 = 2x + dl1, orders MabP | XXP, XXN | MabN (gap a - X1 = dl1); (C + a)/2 in (0, pi)
  and |C - a| < pi on every box. 10: the full left and right sums (p0 .. down, j .. down) are (top0, +-top1) minus
  /plus the two components of the 'three' equation (mid4_lower_sym.top9_identity): PROVED 31 Dec in generic symbols
  (mid4_generic_sym.top9: S, D, X, X1, P, p, J, A, F free, a0 = Wn - F the one relation needed, j and Z by their
  formulas; list order from the root); |top|^2 - 1 = Po10.
  11: mode 11 mark u = D + pi, (E', E', {Tr, K0}), value - 1 = (v2 - u) cos(I + D - t) by the definitions
  (mid4_escape_sym.mode11_mark): PROVED 31 Dec in generic symbols (mid4_generic_sym.mode11_mark: y, P, u, v2
  free). Controls (a wrong coefficient in mode 7, the sign of t in mode 11) are rejected.
  Arb fix found on the way: sympy writes derivatives of tan with cot; cot now evaluates as cos/sin (finite at pi/2).
- Identification (mid4_ident.py, mid4_ident.json): on {Fo = 0, Po = 0}, after a substitution sigma justified by
  one outgoing equation each (6: a from A = B, v0 from Rr = C, S = D from (T - O).n_D = 1; 7: ca, v0, u1 =
  tan(asin z), T6 from R = C, and the half-angle identity; 9: J from C = a, l = 0; 11: S = D), every incoming
  equation and Pn is an integer combination of outgoing equations, Po, and (7, 8, 11) outgoing equations times
  named functions; folds and side conditions certified on the outgoing enclosure. 10: ALL OK (structural).
  Others: the fit gives integer multipliers (residual ~1e-18 at two k) for every row; rows proved exactly so far:
  8 rows 0-2 structural, 5, 6 by expand_trig (probe); 6, 7, 9, 11 rows not closed by sympy (identities through
  relation (1) and nested atan; the complex-exponential test cx_zero.py is exact but did not finish on 8-3 in 9
  min). For these switches the hand argument of middle.md "Switch proof" was re-derived and checked as follows
  (mid4_ident_num.py, 31 Dec): 50-digit Newton on the augmented outgoing system (Fo, Po) at k*, then every
  incoming equation and Pn at the mapped point: max residual 1e-50 at all six switches (6-11), while the same
  residuals at the outgoing solution at k* + 1e-6 are 1e-6 to 4e-6 (control). Side conditions of the hand
  arguments (6: TO_y > 0, D - atan(TO) in (0, pi); 7: D + F, G in (0, pi); 8: sin(a - X1) > 0; 9: C, a in
  (0, pi); 11: D, S in (0, pi)) and all fold ranges certified on the outgoing enclosure (mid4_ident_ranges.json,
  ALL OK). With the certified containment of the mapped ball in the incoming Krawczyk uniqueness box, this
  identifies the zeros. Grade: hand-checked plus 50-digit numerics, not a symbolic certificate, for 6, 7, 9, 11
  and 8 row 3.
- Controls: section 14. Final consistent re-run of the windows and escape rows: section 15.

## 9. RT4 insert.md, direct, t late on both lists [.4564164, .5100242], modes 12-18 — CHECKED 31 Dec
- Construction from the text (ins_cons.py, mpmath, own code; starting points by continuation from my mode 11):
  13 unknowns z, m, d0, x+y, u, z2, J, rho, v2, cos D, cos P, cos((r1+r2)/2), sin((r2-r1)/2), mode by mode as the
  text prescribes (gaps (D, P, L, Z1) and (Z2, R, a0, X), arcs of radius 1/s about U2, U3, unit arc about -E,
  arc of radius 1 - s about B*, measures mu and xi, cos G = cJ + n_x implicit in G from 17).
- Switches (ins_join.py): for 13..18 the outgoing and incoming signs of the text's table vanish at the same k to
  15 digits, inside the text's 1e-9 brackets (k* = .468592032178, .468981974074, .473964466235, .485237014385,
  .487251767212, .507226518580), answers equal to 1e-40; switch 12 (from my mode 11) at .45641655778 in
  [.456416557, +1e-9], answers equal to 7e-15 at k* + 1e-12.
- Pieces (ins_cons.build/checks) at 21 points: every segment along its stated direction with length >= 0, arcs
  >= 0 (zero exactly where the text says), K0 = B* + (1-s) n_L + s b2 e_L, K1 = B* + (1-s) n_R - s b1 e_R,
  K1 = B(V) + n_a0 + u e_a0, the escape-section angle orders; summed length = q(p + j + J + |mu| + |xi|) to 1e-35.
- Krawczyk (ins_kraw.py, own sympy port of the system; mode 17-18 add G with cos G = cJ + n_x; in 18 the C - D
  order is dropped since D = C is an equation): agrees with ins_cons to 1e-34 (residual) and 1e-40 (answer).
- Escape (ins_escape.py): faces per mode, identity rows (E,E,unit), (U2,E',K0), (unit,E',B*), (U3,E',K0|K1),
  (V,E',BV); excess rows (E,E,U2) with b2 and (E,E,U3) with b1, value - 1 = (1/s - 1)(1 - cos h) + b sin h; the
  X rows X1-X5, value - 1 = sin h (w - k tan(h/2)) (+ nu cos h in X4); marks u = 0, pi + t, pi/2 + t and the mode 13
  mark at u = Z1 + pi. All rows, excess rows, X rows and marks proved in generic symbols (ins_escape_sym.json, half-
  angle zero test, True throughout).
- Lower bound (ins_lower.py, engine2 lists; xi is the DIRECT system at rotation pi - v, not the mirror): exact
  identities in generic symbols (ins_lower_sym.json, all True for 12-18: S_L(jP) = e_I, first of JN/XCP = e_A, full
  left = top, full right = its mirror, S_R(p0P) - S_R(xi1Q) = e_C - e_G, S_R(xi1Q) = e_G, chord lemma, mode 12
  S_R(PLN) = e_D); lemmas: s-band, 1/s band monotone, xiQ band of density in [0, 1], closed quadrant after END.
  Point scan: max |S| - 1 = 0 in every mode, W = q x answer.
- Switch windows (ins_switch.py): ends, implicit derivatives and the mapped-ball containment ok for all seven
  (k* = .45641655778056, .46859203217755, .46898197407444, .47396446623487, .48523701438533, .48725176721176,
  .50722651857966). Relaxed covers: each relax tied to the switch sign by the identity written beside it in the
  file; switch 12 incoming uses b1, b2 >= 0 past k* (b = (1/s - 1) tan Hh); switch 14 outgoing uses the mode 13
  X3 quantity, decreasing on the window (derivative -4.68) and zero at k*. Covers (ins_switch.json, 31 Dec): ALL SEVEN OK, no failed box (outgoing/incoming boxes 12: 8/3, 13: 22/9, 14: 1/10, 15: 3/8, 16: 4/7, 17: 3/8, 18: 6/5); window 13 starts at .46859203, 2e-9 below its bracket, to take the end of the mode 12 sweep where only the crit13 relax closes the gap test.
- Sweep (ins_sweep.py, unit 1e-3, boxes 1e-5, 1e-7 in 13, 1e-6 in 18): 57/57 units, 19354 boxes, 0 fails (ins_sweep.json, run_all.sh all, 31 Dec): 12 [.456416558, .46859203] 7211; 13 [.468592033, .468981974] 3905; 14 [.468981975, .473964466] 557; 15 [.473964467, .485237014] 2294; 16 [.485237015, .487251767] 552; 17 [.487251768, .507226518] 2012; 18 [.507226519, .5100242094] 2823.
- Identification (ins_ident.py, ins_ident.json, 31 Dec): ALL SEVEN OK. At any outgoing zero with Po = 0 the mapped
  point is an incoming zero with Pn = 0: a substitution that is Po = 0 itself (cP = cD at 15, u = 0 at 17) or
  overrides of derived quantities each justified by an outgoing equation, Po = 0 and a range condition on the
  outgoing enclosure (ins_kraw.system(mode, ov)); then every incoming equation is structurally an outgoing one
  except two to six per switch, each settled by a small generic identity: the K-from-U lemma (K = B* + (1 - s) n +
  s b e, both signs), (K1 - K0).n_Z1 = sin d (s b1 - (1 - s) u) + sin d0 Po14, the frame lemma, the mode 12 centre
  lemma, the U2 / U3 lemmas at r2 = I / r1 = F, the K1 - BV edge, 'three' at X = C (z = z2, J = 2z), the chord
  half lemma (as the rational identity B(1 - sD) = 1 - s/D in exp(i angle)), the chord form, Po13's half-angle
  form, cos atan. Switch 12 (from mid4 mode 11): overrides D, P, the top offset rho (top0, -top1) and the centre
  U2 = U3 := U2 of mode 11 (Po12 = 0, U2x + x < 0). Two false negatives of the half-angle zero test were met on
  the way (tan of a half difference); both identities were re-checked in an equivalent form.
- Early orders (any t early) on [.47, .512] (direct_early5.py, direct_early5.json, 31 Dec; [0, .47] is rt3_orders):
  insert.md's five masses p, w, A, B, V at 0, pi, t, pi + t, pi + t/2 (scaled = text / q); both lists checked against
  engine2's rotation of the triangle normals (vectors to 1e-36, angle order as stated); four cases with insert.md's
  rule (with down start at or before the first known-early entry, without down after the last known-late one).
  Weights: my own float LP per .002 block (512-gon inner bound), rounded to integers, certified on the block in arb:
  168 boxes, 0 fails at scaled goal 2.14 (LP optima >= 2.160); goal 2.15 on [.510, .512] for bridge modes 20, 21,
  whose certificate is E < .869 = 2.1439 q there. The three-case test without V (rt3_orders' form) fails above .503
  (case 2 optimum 2.1377 at .505), which is why the text adds V. Controls: goal x 1.02 fails; case 3 rows under the
  case 2 rule fail.
- Controls: section 14 (and the early-order controls above). Final re-run: section 15.

## 10. RT4 bridge.md, direct [.5100242, .51134], modes 18-21 — CHECKED 31 Dec
- Mode 19 (bridge_kraw.py, own sympy system): unknowns z, m, d0, cos I, ph = (d - b)/2, rho; u = tan(dl/2) with
  dl = asin(sin ph / c) - ph (u itself is badly curved, 1 - c cos dl ~ 1 - c); predictor Krawczyk (centre
  z0 + zp (k - km), mean-value residual), ~5x wider boxes. Answer agrees with mode 18 at the switch (2.127138937216875)
  and with the report's enclosure at .511 (q x answer .86179762740).
- Escape (bridge_escape.py; rows (E,E,unit), (E,carc,K), marks 0, pi + t, pi/2 + t): all identities proved in
  generic symbols (bridge_escape_sym.json, ALL True; controls 1/s radius and -u in K rejected).
- Lower bound (bridge_lower.py; atoms p0, j, J, bands xi1 on [pi - B, pi - F] density q and xic on [pi - d, pi - b]
  density q/c; down split p + cj + sJ): identities L1-L5, R0-R4 and lemma C (c + (2 ph)^2/2 <= 1) proved
  (bridge_lower_sym.json, ALL True, both controls rejected); closed quadrant on the right; strict engine2 without down.
- Modes 20, 21 (bridge_upper.py, unscaled; 21 is rt3_slope_first's system exactly, 20 adds f, J and the two text
  equations). Answers: mode 20 at .5112915221 matches mode 19 (0.86204167554112 vs ...117564 at the bracket); .51131
  and .511338 inside the report's enclosures. Certificates (bridge_upper_cert.py, from the rt3_slope pattern):
  escape with K point, lower with closed-quadrant skips (J horizontal in 20), hand tests c + (bet - alp)/2 < 1,
  Z in (0, b), p > A, E < .869, J <= 2 sin(e - delta) (20), p <= 2c sin(alp - e) (21), without-down bounds;
  suffix identities ~1e-48 at both ends of both modes.
- Sweeps: mode 19 [.5100242144, .5112915219] 13 units, 1285 boxes, 0 fails (bridge_sweep.json); mode 20
  [.5112915229, .5113345180] 28 boxes, mode 21 [.5113345190, .51134] 10 boxes, 0 fails (bridge_upper_sweep.json).
- Mode 18 end (insert): escape X4 accepts the concavity form f(H) >= 0 (f(h) = w sin h + (nu + 1 - s) cos h - (1 - s)
  concave on [0, H], H < pi/2, so min f = min(nu, f(H))); the insert mode 18 sweep stops at .5100242094.
- Switch windows (bridge_switch.py on the ins_switch machinery; bridge_upper_switch.py), all OK 31 Dec:
  19 (18 -> 19): Po = -sin(t + G + I), Pn = ph; window [.5100242094, .5100242144]; k* in [.51002421349431, +2e-15];
  mapped ball contained; outgoing 41, incoming 10 boxes. Relaxes: out 'xi span G' (g0 - G = pi - t - I - G, Po =
  -sin(g0 - G)); in unit-K = u, carc-E = u/c, dl, carc = 2 ph, I - B = 2 asin(sin ph / c), gap Bb = dl, all of the
  sign of ph.
  20 (19 -> 20): Po = cos B - cos F (Po' = 111.6), Pn = 2 sin(e - delta) - J (Pn' = 100); k* in
  [.51129152202721, +4e-15]; outgoing 2, incoming 9 boxes. Relaxes: out pos 'unit' = B - F (B, F in (0, pi)), in
  'J2sin' = Pn.
  21 (20 -> 21): Po = J (Po' = -193.5), Pn = p - 2c sin(alp - e) (Pn' = -3.17); k* = .51133451809181240519;
  outgoing 1, incoming 10 boxes. Relaxes: out 'J>0' (order test and the J element's x-component, both = J), in 'p2c'.
  Identification at 20 and 21 (the text's map lam = B0, alp = G, bet = H, gam = I, p = q p_old, J = 2z; identity at
  21): 50-digit Newton on (Fo, Po), then the incoming angular equations and Pn at the mapped point: residuals 6e-41
  (20) and 3e-51 (21), controls at k* + 1e-6 2e-4 and 3e-4. Interval: Krawczyk on the square angular subsystem of the
  incoming mode (10 equations in L, l, A, a, B, b, G, g, p, J for 20; 9 for 21; independent of the lengths) over the
  k* bracket proves a unique root in a ball of radius 3e-12 (20) / 1e-14 (21) that contains both the mapped outgoing
  enclosure (spread 1.2e-12 / 8e-32) and the incoming enclosure (2e-13 / 1e-33). The answer depends only on these
  angular unknowns, so the values agree at both switches. Grade: interval uniqueness plus 50-digit numerics for the
  mapping (as for 6-11).

## 11. RT4 overlap.md, both [.35274, .38026], sigma = +1 on [.35274, .363156988], sigma = -1 on [.371504085, .38026]
— CHECKED 31 Dec (sweep 21224 boxes, 0 fails)
- Construction from the text (ov_kraw.py, own sympy system; Codex's guesses only seed Newton): local modes 3, 1, 0, 2
  for each sigma (keys 103, 101, 100, 102 / 203, 201, 200, 202), unknowns tan A, cos g, p, J, n, m, l, o (+ tan D, r0
  in 1, 3; + tan i, tan B, tan C, l2 in 2). At three points per mode: half length = p + J + S0 to 25 digits, every
  piece >= 0, joins agree. Answer 2q(p + J + S0). Early-t case: rt3_orders.py on [0, .47] (as for direct.md).
- Escape (ov_escape.py; DE engine with the symmetric path's faces): rows (U', E', K) (not 3), (L', E', V) (1, 3;
  L' = T for +, F' for -), (K', E', U2) (2); marks u = 0 [{F}, {T}, bottom], u = pi/2 + t [bottom, {E}, {F'}]; in
  mode 0 two conditional marks at N angle M + sigma C (ties L', E') and M - sigma A (ties K', E'), each used only
  when its condition sm - tan A, sl - tan A is >= 0 or relaxed at a switch. Symbolic (ov_escape_sym.json, ALL True):
  row lemma G - 1 = (X + s Phi Y + O).n_v + (r_N + s r_P - 1), mode 1 V centre (+ and -, exponential zero test),
  both marks, sm_mark, sl_mark. Controls rejected: P weight c for s, C + 1/10, sm_mark + 1/7.
- Lower bound (ov_lower.py, engine2 lists; p at 0, J at pi/2 + t, lambda at pi + v, mirrors at -u, down split
  equally; densities assigned structurally): masses, W = answer, 2(p + J + S0) < 2.18, skeleton and atom order,
  cJ horizontal, Q bands after pi/2; band walk (unit band ends matched by enclosure overlap, s band by the tangent
  lemma and the analytic sign of sin(v_mid - v0), 1/s band by s + span <= 1); full sum strict; strict engine2
  without down. Symbolic (ov_lower_sym.json, ALL True): rows (with mirror normal n_{-phi+u}), S1, S3 +-, S4, S5 chord
  identity +-; controls S4 x 2 and C + 1/50 rejected.
- Switch windows (ov_switch.py, ov_switch.json), ALL EIGHT OK 31 Dec. Ends, implicit derivatives, k* to 25 digits,
  50-digit identification (residual <= 4e-51, control at k* + 1e-6 between 1.9e-6 and 3e-5), mapped-ball containment
  by a Krawczyk on the hull with uniform radius (mapped spread <= 2.5e-13), relaxed covers (out/in boxes):
  +0 (3 -> 1) k* = .35274682585040, 3/8; +1 (1 -> 0) .36047181462552, 2/9; +2 (0 -> 2) .36130426704635, 7/4;
  -0 .38025618198004, 2/9; -1 .37549445684092, 5/6; -2 .37310297840085, 3/8. Quantities: 3 -> 1 tan A / tan A
  (m, l, o, B - A, C - B all vanish with A); 1 -> 0 tan D cos C - sin C / sm - tan A; 0 -> 2 sl - tan A / tan A -
  tan i; relaxes O {A}, N {A, B-A, C-B, m, o}; O {D-C}, N {smA}; O {slA}, N {A-i}. Meeting windows with the central
  interval: m+ [.363156988, +1e-9] and m- [.371504084, +1e-9], tan i changes sign (derivative -5.2 / +5.2), relax
  {i, A-i, s band}: 11 boxes each, ok. A bug found on the way: the mapping wrote tan C with a sigma factor (fixed).
- Sweep (ov_sweep.py: Krawczyk, escape, lower per box; boxes 1e-5, 2e-7 in modes 102 and 202 where the escape gap
  margins are ~1e-5): 100/100 units, 21224 boxes, 0 fails (ov_sweep.json, 31 Dec): 103 [.35274, .3527468] 1,
  101 [.3527469, .3604718] 812, 100 [.3604719, .3613042] 1433, 102 [.3613043, .363156988] 9264; 202 [.371504085,
  .3731029] 7995, 200 [.373103, .3754944] 1216, 201 [.3754945, .3802561] 502, 203 [.3802562, .38026] 1. The gaps
  between consecutive modes are the switch windows above; the ends meet the central interval's m+/m- windows.

## 12. RT4 central.md, both [.36315, .37151] — CHECKED 31 Dec (theory re-derived, own code for every check)
- Theory re-read line by line: dual of the finite problem (3) (separation on the unit ball image, attainment, tight
  rows), coefficient recursion (4) (sum of the vertex coefficients after each step; sin(M - t) = a, cos(M - t) = b),
  hinge rows (1) as the maximum projection over the band (contributions positive then negative), chord error
  1/(8 m^2) giving (5), monotonicity in m by zero filling and linear splitting between coarse knots (hinge rows have
  breaks only at coarse knots), lower bound by the projection lemma with the overlap.md lists, upper bound by the
  convex symmetric path T, P_w, D, E. Band Lipschitz step re-derived: G is translation invariant (n_N + s n_P + c n_Q
  = 0), radius about T at most D_m < 1.08, weights 1 + s + c < 3, nearest knot within 1/(2m) in w hence in angle, so
  the band sum is >= 1 - 1.62/m >= 1 - 4/m. No gap found.
- Uniform estimates (6) and the n range (cent_check.py, own Dual class over arb, model rows re-derived from the
  text, chord lemma min(f(0), f(1)) - (sup f' - inf f')/4 with directed rounding; central.json as DATA only):
  166 accepted subintervals, contiguous over [.36315, .37151], 0 fails. Controls fail as they must (B bound tighter:
  13/40 fail; p > .95: 40/40; lower target raised: 40/40).
- Escape outside the band (cent_events.py, own code on the direct_escape interpolation routines): points T, D, E
  and mirrors from the closed forms x = (1 + n cos(g + t))/(2c), (X, H), h; marks u = 0 (D, T, bottom) and
  u = pi/2 + t (bottom, E, D'), proved identities; the band rotations pi + v, |v - M| <= atan(1/8), excluded and
  their ends tested strictly. 3D bisection of (k, n, cos g) in [.36315, .37151] x [.149, .246] x [.132, .148]:
  215 accepted boxes, 0 fails (Codex's events.py, which also handles the band with fixed triples: 237). Controls
  rejected: no band exclusion (11 fails), h - 1e-3 and h + 1e-3 (5 each), band halved (11).
- Values against the overlap formula (cent_lp.py, cent_lp_check.py: own LP from the displayed formulas, HiGHS with
  1e-10 tolerances, then the point rescaled to exact feasibility in 50 digits, so the lower value is a true lower
  bound on L_m; the upper value is the float optimum, not certified):
  k = .363156988 (overlap mode 102: .69140434834), m = 3200: [.69140434107, .69140436142];
  k = .371504085 (overlap mode 202: .70410004521), m = 3200: [.70410003855, .70410007934];
  k = .3673, m = 800: lower .697733225498 (central.md prints .697733225497719).
  Both joins agree with the overlap formula within the 1/(8 m^2) bracket. (A first run at HiGHS default 1e-7
  tolerance gave lower ends 5e-9 to 2.5e-8 too high, an infeasible point: hence the rescale.)

## 13. Joins between proof sections (31 Dec)
- .23321: RT4 mode -1 = thin.md D1 (1e-40, section 7). .35274: RT3 middle mode 3 .67521181750588729842736232 =
  RT4 overlap 103 .675211817505887298427362321; .38026: RT3 mode 4 .71703394994836539130243520 = RT4 203
  .717033949948365391302435205 (mid_cons vs ov_kraw, 25 digits). .51134: bridge mode 21 is slope.md's system
  (section 10). .5203: slope.md and lower.md are the same one-arc system. .627, .66156, .46822: the cap formula of
  both.md and caps.md (same system, section 6 C). .9695: Z on both sides.

## 14. Controls across the box tests (controls_all.py, controls_all.json, 31 Dec)
At a box in the middle of direct 1, 4, middle 8, insert 15, bridge 19, overlap 101 and 201: the test passes as written;
escape at threshold 1.01 fails in all seven; the strict lower-bound tests fail at LHI 1.05 (direct 4, middle 8),
1.1 (direct 1), 1.2 (overlap) and 1.5 (insert, bridge), so every strict test is exercised. Tight intervals are proved
by exact identities whose own controls are in the *_sym.json files. Lean (RightTriangle.lean, the three generic
lemmas, standard axioms): 8 statement mutants, all rejected (paperA/lean-mutants).

## 15. Final consistent re-run and release state (31 Dec)
An audit of file times found result files older than code they import. Edits that cannot change a result were
classified by reading them (boxes.py: a comment; thin_lower.py: an LHI control defaulting to 1; mid_switch.py:
controls() appended; mid4_ident.py: a range-table label read only by mid4_ident_ranges, re-run at once;
ins_switch.py: window starts of 12 and 13 only). Every other stale result, plus rt2b_lower (engine2.py was edited
while it ran), was re-run from scratch by run_all.sh final (the FINAL list in run_all.sh; old files kept in
prefinal/): superseded by a full run, `zsh run_all.sh all` from an empty final_logs/ (31 Dec 07:10 to 19:32, then
the three capped items resumed from their checkpoints, to 1 Jan 03:24): 74/74 items exit 0 and pass validate.py.
Fixes made on the way: rt4_high_early's degenerate f = g box was skipped silently (now tested; the count
changed, 0 fails); rt4_high_local needs its deep pass (20 bracket fails at depth 18, 0 at depth 22, 155,565 boxes);
rt2b_controls' criterion corrected; direct_switch_ident_run.py called identify where identify2 is the method (the
runner is new; the 30 Dec result was identify2), now fixed and checkpointed; direct_lower_sym runs mode -1 only
(modes 0..5 never closed in sympy, graded by direct_tight_num); direct_escape_sym needed 6.7 h (cap raised to 10 h).
A clean run takes about 13 hours on one core.
Superseded files left out of the release: rt2b_lower_b.json (rt2b_lower.json now covers 497..626 alone),
rt3_high_farsmall.json (its far and small entries are in rt3_high_lower.json), direct_early_orders.py output (the
three-case form that fails above .503; summary kept as direct_early_orders.summary.json), stale_prebal/.
direct_switch_ident.json now has a writer (direct_switch_ident_run.py); mid_switch_controls.json is written by the
run_all.sh line of the same name.

Reconciliation (1 Jan 05:40, after the Codex fix check): three items had been finished outside run_all.sh on
31 Dec (rt2_crossing, skipped in RUN_ALL.out because an aborted start at 07:09 had marked it done; rt2b_controls and
rt4_high_local, re-run by hand at 09:39-09:41 after the fixes above). They and rt2b_switch (new check 5: the one
box of rt2b_lower_slope.json that fails only its d > 0 test, [.49649824523265623, .49649901103], re-run without
that test, since d > 0 there by checks 1-2; 1 box, 0 fails) were re-run through run_all.sh: all exit 0 and
validate. validate.py was rewritten: every verdict is a record; empty results, nonempty fails lists of any name,
[count, failures, skipped] with a skip, controls that did not fail or did not run, stale exemptions and coverage gaps
(the 'mode|lo|hi' units of every sweep must tile the stated range except exactly at the switch windows) all fail,
as does python -O. validate_selftest.py plants ten such bad results; all are rejected. Every result file passes.
run_all.sh now quotes each argument, unsets PYTHONOPTIMIZE, restarts any resumed item whose code hash changed since
its first start, and logs each run to final_logs/STATUS.tsv; `zsh run_all.sh report` writes
final_logs/FINAL_STATUS.tsv, the consolidated record (74 items: last rc 0, validation 0, done, and a fresh
validation of every result file OK; rows before 1 Jan 05:40 are taken from RUN_ALL.out).

Second fix check (1 Jan, after the reframing): validate.py now also requires every verdict path listed for the file
in validate_schema.json (written by --snapshot from the certified run after every file validated: 71 files, 9,599
verdict paths), a positive certified count in every [count, failures] verdict, and exemptions that match the exact
documented value (the waived box [.49649824523265623, .49649901103, 'domain d>0']; skip counts with an empty failure
list). validate_selftest.py now plants 16 bad results plus python -O, including the six bypasses Codex reported; all
17 are rejected, and it runs as the run_all.sh item validate_selftest. cent_lp_check.py now has acceptance conditions
and a result file (scaled point violates nothing by more than 1e-9, lower bound below 2qL_m, and at k = .3673, m = 800
lower .697733225497696 >= the paper's .697733225497, with the paper's upper .697733361774 between it and 2qL_m =
.697733364624). run_all.sh now versions every item by deps.py (its scripts, closed under local imports, and the
first certificates' data files they read): .done holds the hash it passed with, and a done item whose hash changed
runs again. Seeding the hashes found one stale result, direct_lower_sym.json (written 31 Dec 10:15, before its
runner's 19:39 edit), re-run 1 Jan 05:57: OK. `report` exits nonzero if any item is not clean; final state: 75 items
(74 checks and the self-test), all clean.

Owed for release only: the Codex referee on the staged folder and its fix check.
