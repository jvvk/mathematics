# Claude check of Codex route 1 (2026-12-30)

> **Superseded in part (2026-12-30, after the Codex referee).** This is the working log as written. Where it
> differs from the paper and from the scripts in this folder, the paper and the scripts are right:
> - `dnum.py`, `dnum3.py` and `cend.py` were scratch scripts and are not archived. They were rewritten as
>   `check_d_equations.py` and `check_c_end.py`; their outputs are `check_d_equations.out` and `check_c_end.out`.
> - The residual bounds below (1e-40, 6e-25) were not reproduced. The archived run gives max |P|,|T| = 1.69e-38 at
>   252 points and max |Y| = 4.82e-28 at 4 roots.
> - The shoelace check below used a different normalisation; the archived check compares the first moment in X
>   with v^2 a B / 3 (max discrepancy 7.11e-15 at 50 pentagons).
> - "~85 random ends" is 83 real samples, of which 31 are geometrically admissible; the identities are algebraic and
>   are tested on all 83. The moment multiplier depends on J as well as C.
> - The multistart searches `dsearch.py` and `csearch2.py` (3000 and 800 starts) are not archived and the paper
>   does not rely on them.

Type (d):
- Lemma S (symmetry) proved independently by Claude (d-symmetry-claude.md); agrees with Codex's first paragraph.
- Triangle formulas h, m, a, k, n re-derived by hand: correct; omitted incidences are implied.
- Discarded factors x, y, y+1, 2y-1, t-1, t+5, t+y and the range y > 1/2: each justified (convexity, centroid at X=0, h>0).
- verify_d.py rerun: identical output. Surviving root checked exactly: h=k=4, m=n=0, so M=N (degenerate).
- Independent model (dsearch.py, 9 unknowns, 10 equations, 3000 starts): 2382 zero-residual runs, all degenerate.
- Pentagon equation B: CHECKED (2026-12-30). Shoelace first moment of V,U+,W+,W-,U- divided by v^2 a equals 2B
  exactly at 6 random points (ratio 2.000000000000).
- Quad equations P, T: CHECKED. My own derivation (scratchpad dnum.py: plane through U+, M, N by direct solve, W+ on it,
  |g| = 1) solved for (t,l) at 98 random (v,y); Codex's P and T vanish at every one (|P|,|T| <= 1e-40, 40 digits).
- Quad equations Y, Y2: CHECKED, with a FINDING. Both are the Y coordinate of the quadrilateral centroid, computed
  once by the YZ projection and once by the XZ projection (PROOF.md says "compute the polygon centroid twice").
  Numerically, wherever my cleared Y-centroid residual vanishes on the P=T=0 surface, both Y and Y2 vanish
  (|Y|, |Y2| <= 6e-25 at 5 independent roots, dnum3.py). Neither vanishes on my in-plane (X/Z) centroid curve.
  So Y2 is redundant given P, and the elimination never uses the second in-plane centroid condition of the
  quadrilateral. This does NOT break the proof: dropping a necessary condition only enlarges the solution set,
  and the enlarged set {B=P=T=Y=0} still has only the degenerate root for y > 1/2. The paper must state the
  system honestly as "four of the necessary conditions already suffice".

Type (c):
- verify.sh rebuilt and rerun (clang, 21 s): output identical to verified.out (625 boxes, 586 in B, 39 in P, 0 uncovered;
  Jacobian nonsingular on P; projected Hessian det in [37281, 63219] on B).
- Moment identities E n = 0, E nn^T = I/3 re-derived (divergence theorem + tangency at centroids); |V| <= 3 bound
  re-derived; the three pentagon-vanishing mean-zero polynomials checked.
- Independent model (csearch2.py: six tangent planes, any combinatorics, 800 starts from random type (c) shapes):
  675 zero-residual runs reported as type (c), all with vertex gaps ~1e-7 (collapsed); genuine type (c): 0.
- cert.cpp / tree.h / affine.h / local.py AUDITED line by line (2026-12-30): outward rounding via nextafter, box
  constants, Side::get against PROOF.md, test() against F0-F6, singular-end bound, Taylor model, G combination,
  interval Gaussian elimination and projected-Hessian argument all sound.
- One-end reconstruction CHECKED (checks/cend.py, 50 digits, ~85 random ends at C in {0.2,0.35,0.5}): formulas
  transcribed by Claude from the PROOF.md text, compared with direct geometry (pentagon planes, triangle from its
  centroid, the other tangent plane through P+P-, Q+- solved from the quad centroid). Max error <= 2e-49 for
  X^2=SH/C, n', U, V, k, scaled x of L, Q+, Q- (X_U, X_V), M_Q, E_Q, Q_X, D_X, Pw=UV.
- Moment equations F4-F6 CHECKED: direct area-weighted sums of the three mean-zero polynomials over triangle+quad
  equal const(C) * P J/sqrt(H) for J = ZZ, XX, YZ (spread <= 1e-47 at fixed C), so each Sigma = 0 is necessary.
- By hand: r1 >= 0 (a vertex of a convex pentagon cannot be a strict local minimum of a linear height above its
  global minimum 0); |E| < 1 and 1/2 < M < 2; C in (1/9, 39/64); one non-pentagon normal has X^2 >= 1/3 (E X^2 =
  1/3 and pentagon normals have X = 0); F0-F3 (middle edge shared, the two end frames differ by X -> -X).
- Verdict for (c): every step of PROOF.md checked by Claude independently, the certificate rerun identical and its
  code audited. Computer-assisted (floating-point interval arithmetic); not Lean-able as is.
