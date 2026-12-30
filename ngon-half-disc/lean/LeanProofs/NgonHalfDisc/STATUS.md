# Half the area of the disc — round 2

> Note (30 December 2026, Claude): the paper's 48-digit certificate for p_4 now uses the sharper Cauchy remainder 2(2L)^(N+1)/(1-2L). `Cauchy.lean` proves the earlier, coarser bound 2^(1-N), which is enough for `Quad.p4_tight` (14 places); the 48 digits rest on `verify/certificates/quadrilateral.py`, not on Lean. Paths below are for the release layout (`lean/` of jvvk/mathematics ngon-half-disc).


Lean 4.36.0 with Mathlib 4.36.0. Names below are relative to `Ngon`. The 189 round 1 declarations are unchanged. There are 43 new Lean files, 333 new public theorems and lemmas, and 522 public results altogether. The only change to the original Lean files is to the imports and audit in [All.lean](All.lean). The root module remains its symlink.

## What is proved

| Request | Result | Main theorems | Axioms |
|---|---|---|---|
| 1. Relative expansion through degree 3 | Proved with a uniform remainder for all n ≥ 4 | [third_order](Third.lean), [bracket](Rational.lean) | A |
| 1. Every fixed order | Proved with one sequence of coefficients, independent of the requested order | [every_order](AllOrders.lean), `Series.common_series` | A |
| 2. All n from 5 to 25 | Proved strict rational intervals, with different widths from the source | [interval_rule](Tangent.lean), [p5_interval through p25_interval](Table.lean) | A |
| 3. Quadrilateral | Proved 14 rounded decimal places | [Quad.p4_tight](Precision.lean) | A |
| 4. Sampling and the radial computation | Proved for the probability law and exact real bisection | [normalized_exponentials](Sampling.lean), [bisect_spec, explore_error](Bisection.lean) | A |
| 4. Exceptional set, moments and formal algebra | Proved the exponential bound, general equation (4), order bound and five formal weight identities. Partial identification of the averaged coefficients | [rare_G](Rare.lean), [dirichlet_moment](Products.lean), [partition_formula](Partitions.lean), [Series.weight_order, Series.five_weights, Series.unique_weights](Weights.lean) | A, B |
| 4. Quadrilateral series | Proved the analytic remainder for every degree, the product bound and the integral of every polynomial product of the prescribed form | [Quad.cauchy_error, Quad.product_tail](Cauchy.lean), [Quad.ball_monomial](Ball.lean), [Quad.integrate_series](Convolution.lean) | A |
| 4. Sorted domain, volume recurrence and bisection | Proved, including coordinate permutations, ties up to null sets, zero ordinates and repeated values | [Envelope.sorted_law](Cones.lean), [Envelope.fraction_recurrence](Fraction.lean), [Envelope.share_split, Envelope.portion_initial](MeshLaw.lean) | A |
| 4. Arbitrary precision | Proved the mathematical convergence and existence of rounded runs in the real model | [Envelope.Run.bounds, Envelope.target](Tree.lean), [Envelope.run_exists, Envelope.arbitrary_accuracy](Accuracy.lean) | A |
| 4. Checks and finite precision | Partial. Proved the source constant checks and recurrence stability. Local machine error estimates and program conformance remain open | [Envelope.analytic_checks, Envelope.rational_checks](Checks.lean), [Envelope.margins, Envelope.pi_rounding, Envelope.taylor_margins, Envelope.recurrence_stability, Envelope.test_fractions](Margins.lean) | A |
| Excluded computations | No kernel replay of the degree-160 Arb result or the 813,627,483-node C++ run | None | — |

A means `[propext, Classical.choice, Quot.sound]` for 520 results. B means `[propext, Quot.sound]` for just `assign_ker` and `assign_bijective`. [axioms.txt](axioms.txt) is the complete output, one line per declaration. No theorem assumes another program's output.

## Reproduction

From the project root, using the existing packages, run

```sh
lake build LeanProofs.NgonHalfDisc
lake env lean LeanProofs/NgonHalfDisc/Main.lean > audit.log
python3 -B LeanProofs/NgonHalfDisc/check_audit.py < audit.log
diff -u LeanProofs/NgonHalfDisc/axioms.txt audit.log
```

The audit must print

```text
520 propext, Classical.choice, Quot.sound
2 propext, Quot.sound
522 public declarations
```

For individual checks after the build, use

```sh
lake env lean LeanProofs/NgonHalfDisc/Third.lean
lake env lean LeanProofs/NgonHalfDisc/AllOrders.lean
lake env lean LeanProofs/NgonHalfDisc/Table.lean
lake env lean LeanProofs/NgonHalfDisc/Precision.lean
lake env lean LeanProofs/NgonHalfDisc/Cauchy.lean
lake env lean LeanProofs/NgonHalfDisc/Accuracy.lean
```

The build emits style and linter warnings. No package update, cache fetch or dependency rebuild is needed. The following optional computations are independent of the proof. The second command regenerates `Table.lean` and prints the comparison.

```sh
python3 -B LeanProofs/NgonHalfDisc/probe.py | diff -u LeanProofs/NgonHalfDisc/probe.txt -
python3 -B LeanProofs/NgonHalfDisc/rows.py | diff -u LeanProofs/NgonHalfDisc/comparison.txt -
```

## Computation and conjecture

The supplied solution suggested the asymptotic conjecture. I first checked the small cases of the moment calculation. Write m = n−1, k = m−1, w = π², A = w/12, B = w²/240, s = R−1, Sⱼ = ∑ Xᵢʲ and Z = max Xᵢ. The [probe](probe.py) evaluates the retained part T of the expansion below using floating-point arithmetic. Its residual is m³·(T − 1 − w/(2m) − w(w−12)/(8m²)). This diagnostic concerns the retained terms only. [Output](probe.txt) includes

```text
3 E(S3^2) 0.11785714 m^3 residual 5.47070099
4 E(S3^2) 0.054761905 m^3 residual 11.795678
5 E(S3^2) 0.028571429 m^3 residual 19.1298788
99 E(S3^2) 3.8493943e-07 m^3 residual 108.721362
999 E(S3^2) 3.6283889e-11 m^3 residual 114.716394
predicted 115.45323883288309
```

The conjecture tested and proved was

```text
(1−pₙ)/(n/2ᵐ) = 1 + w/(2m) + w(w−12)/(8m²)
                  + w(w²+30w+168)/(48m³) + O(m⁻⁴).
```

## How the expansion is proved

The Lean files give the full proofs. The following guide identifies the estimates and the exact algebra used to pass between them.

1. By round 1's `largest_gap`, the left side equals E Rᵐ. In [Weighted](Weighted.lean), the restriction X₀ > z multiplies the integral of a degree-d homogeneous function of the free coordinates by (1−z)^(k+d). Layer integration gives `weighted_beta`. Successively stripping a coordinate proves the full Dirichlet monomial formula in [Products](Products.lean). Expanding a product of sums assigns a coordinate to each factor. [Partitions](Partitions.lean) bijects assignments with a setoid and an injection of its quotient, yielding precisely (4). [Mixed](Mixed.lean) also computes the square and cube by removing one coordinate. With Dⱼ = ∏ᵢ₌₁ʲ (m+i), the results are

   ```text
   E Sⱼ₊₁ = (j+1)! / Dⱼ
   E S₃² = (720+36k) / D₅
   E S₃³ = (362880+12960k+216k(k−1)) / D₈.
   ```

2. [Refine](Refine.lean) proves Sₐ₊₁ Sᵦ₊₁ ≤ Sₐ₊ᵦ₊₁ by summing the nonnegative pairwise products Xᵢ Xⱼ (Xᵢᵃ−Xⱼᵃ)(Xᵢᵇ−Xⱼᵇ). In particular a word of weight d has expectation at most (2d+1)!/m^(2d). Deriving alternating trigonometric inequalities through degree seven by integration, applying the endpoint equation and treating capped endpoints separately gives
   `s ≤ 3 S₃`,
   `|s − (A S₃ + 3 A² S₃² − B S₅)| ≤ 10000 S₇`, and
   `|sʰ − (A S₃)ʰ| ≤ 2100 h 3^(h−1) S₂ₕ₊₃` for h ≥ 1.
3. [Binomial](Binomial.lean) bounds the error of truncating the expectation before degree d by
   `(2·3ᵈ·(2d+1)! + tailC(d+2))/mᵈ` for k ≥ 1 and d ≤ k+2, with `tailC(a)=(2a)!·400ᵃ`. Below s = 1/(4m) the tail is dominated by a geometric series. Above it, the round 1 layer majorant and H(s) ≤ 1−√s/5 give the remaining term by the exponential series. Separately, [Rare](Rare.lean) splits at z²/4 and proves E[Rᵐ 1{Z>z}] ≤ 3m² exp(−kz/10). At the source cutoff z = m^(−2/3) this is at most 3m² exp(−m^(1/3)/20).
4. For d = 4 the preceding moment bounds leave

   ```text
   T = 1 + m E[A S₃ + 3 A² S₃² − B S₅]
         + choose(m,2) A² E S₃² + choose(m,3) A³ E S₃³.
   ```

   [Third](Third.lean) bounds the difference between the binomial truncation and T by 30000000000/m⁴. [Rational](Rational.lean) verifies by clearing denominators that T minus the stated bracket equals `residual(1/m)·m⁴/(48 D₈)`. The degree-seven residual is bounded on [0,1] and D₈ ≥ m⁸. The triangle inequality gives `third_order` with a single constant for every n ≥ 4.
5. For every order, [Approx](Approx.lean) defines a uniform approximation by a polynomial in the power sums with error ≤ C Zᵈ. [Implicit](Implicit.lean) writes δ(t) = (πt−sin(πt))/(2π) = t f(t) = t²g(t) by analytic divided differences at zero. On a root, s = s f(s) + R² ∑ Xᵢ² g(RXᵢ). The vanishing of f(0) and the extra factor in the weighted sum improve the order by one at each induction step. On capped rays Z ≥ 0.4 absorbs any fixed power in the constant. Thus all fixed powers of s have such approximations. This uses the same implicit equation as (3) without interchanging an infinite series with the expectation.
6. By [Means](Means.lean), the average of each such polynomial is eventually analytic in 1/m. In (4) the number of blocks never exceeds total degree, so normalization leaves no pole at zero. The error is integrable with E Z^(d+1) ≤ E S_{d+1} ≤ (d+1)!/mᵈ. [Germs](Germs.lean) subtracts a limiting coefficient and multiplies the residual by m. Uniqueness of limits makes this operation independent of the fitted order. The moment bounds also justify multiplying E sʲ by mⁱ for i ≤ j. [AllOrders](AllOrders.lean) applies the binomial estimate and iterates the coefficient extraction. It proves that a single a exists such that for **every** d there is c > 0 with eventual error ≤ c/mᵈ after summing aᵢ/mⁱ for i < d.

## The 21 new intervals

In each row the strict Lean endpoints are from `pN_interval`, replacing N by the first column. The next two columns reproduce [table.txt](../../../verify/certificates/table.txt). The last column counts common leading fractional digits of the two **Lean** endpoints. For instance the first four intervals give useful bounds without fixing even the tenths digit. The exact endpoints carry more information than a single rounded number. All rows overlap the supplied intervals. The new intervals are strictly inside the supplied intervals for n = 23, 24, 25. For n = 21 and 22 the new upper endpoint is lower and the lower endpoint is also lower. The common prefix need not increase with n because of carries.

| n | Lean lower | Lean upper | Source lower | Source upper | Digits |
|---:|---:|---:|---:|---:|---:|
| 5 | 0.2713115303 | 0.4900493176 | 0.390158089814 | 0.390161932281 | 0 |
| 6 | 0.5309677499 | 0.6881684306 | 0.627612008436 | 0.627706319556 | 0 |
| 7 | 0.7219181640 | 0.8205248419 | 0.788385772650 | 0.788633725581 | 0 |
| 8 | 0.8431601794 | 0.9002245609 | 0.884273127336 | 0.884681725552 | 0 |
| 9 | 0.9142956487 | 0.9456287436 | 0.937941886421 | 0.938448886066 | 1 |
| 10 | 0.9540916016 | 0.9707228147 | 0.967024098510 | 0.967532057822 | 1 |
| 11 | 0.9757103212 | 0.9843551596 | 0.982524302009 | 0.982978004253 | 1 |
| 12 | 0.9872431486 | 0.9916843015 | 0.990686488024 | 0.991106512072 | 1 |
| 13 | 0.9933279520 | 0.9955978170 | 0.995057603569 | 0.995357713457 | 2 |
| 14 | 0.9965176014 | 0.9976772339 | 0.997365061050 | 0.997579496623 | 2 |
| 15 | 0.9981836859 | 0.9987778665 | 0.998585872629 | 0.998739545719 | 3 |
| 16 | 0.9990524949 | 0.9993585651 | 0.999240052129 | 0.999344141403 | 3 |
| 17 | 0.9995053729 | 0.9996640945 | 0.999590827458 | 0.999658988911 | 3 |
| 18 | 0.9997414861 | 0.9998244500 | 0.999779053618 | 0.999822837889 | 3 |
| 19 | 0.9998646773 | 0.9999084246 | 0.999880354448 | 0.999908040349 | 3 |
| 20 | 0.9999290336 | 0.9999523113 | 0.999934957602 | 0.999952310726 | 4 |
| 21 | 0.9999627058 | 0.9999752048 | 0.999964429174 | 0.999975294313 | 4 |
| 22 | 0.9999803550 | 0.9999871269 | 0.999980413085 | 0.999987214505 | 5 |
| 23 | 0.9999896245 | 0.9999933256 | 0.999989126419 | 0.999993390482 | 4 |
| 24 | 0.9999945039 | 0.9999965439 | 0.999993904671 | 0.999996587001 | 5 |
| 25 | 0.9999970790 | 0.9999982125 | 0.999996545347 | 0.999998239607 | 5 |

### Why these are certified

I used the source's radial integral, Taylor bounds and power-sum moments. The two polynomial estimates and the treatment of large coordinates below are additional arguments for this round. No row takes a source decimal as a hypothesis.

* **Lower bound on p.** [Chord](Chord.lean) counts the gaps above 1/2 in units of π. The chord bounds force success when every gap is at most 0.62 in those units, so R ≤ 1.38. The quintic bound and S₅ ≥ S₃² in [Majorant](Majorant.lean) imply s ≤ (0.823 + 2.3s + 3.2s²)S₃. Iterating this inequality with s ≤ 0.38 gives Rᵐ ≤ M(S₃) for the cubic M = `major m`. Its coefficients are nonnegative by `coeff_step` and `coeff_pos`.
* **Tail correction.** For z ≥ 1/2 at most one Xᵢ can exceed z. If Xᵢ = t > z, then R ≤ 2/(1+t) and M(S₃) ≥ M(t³)+M′(t³)(S₃−t³). Subtract the difference between this tangent and (2/(1+t))ᵐ from the upper estimate on this event. [Cap](Cap.lean) and [TailIntegral](TailIntegral.lean) integrate the terms by scaling. The cap contribution for one coordinate is exactly (1−z)ᵏ(2/(1+z))ᵏ. The extra S₃−t³ factor is homogeneous of degree three in the free coordinates, replacing k by k+3 in the scaled expectation. See [Tighter](Tighter.lean), particularly `bonus_bound`, `bonus_mean` and `tight_moment`.
* **Upper bound on p.** The deficit bound in [Minorant](Minorant.lean) starts with s ≥ 0.822 S₃−0.406 S₅ on roots. [Tangent](Tangent.lean) first proves that a root requires Z ≤ 0.6 by bounding the sine of the largest complementary coordinate by its distance from π. The round 1 tangent bound at Xᵢ then adds 1.72 s S₃. Since S₅ ≤ 0.36 S₃ there, this adds at least 1.14 S₃². On capped rays S₃ ≤ min(Z²,Z³+(1−Z)³) and S₅ ≥ Z⁵. The same bound holds after subtracting `levy Z` on Z > 0.57, a polynomial in Z−0.57 of degrees one through four. Scale this one-coordinate integral, then apply Jensen to E Rᵐ. This proves `strong_moment`. The sign of the lower bound on E R is verified separately in each row.
* **Calculation size.** [rows.py](rows.py) tries z = 0.50, …, 0.60 using exact fractions. Only the selected rational is used by Lean. [comparison.txt](comparison.txt) reports 100z. The kernel checks 21 applications of `interval_rule` by `norm_num`. Each has five shifted binomial sums of lengths 4, 7, 10, 4 and 7, four positive-part moments and fixed rational operations with m ≤ 24. There is no enumeration of simplex cells. Across iterations the certified p₅ interval improved from (0.1246856157, 0.5659398211) to (0.2713115303, 0.4900493176). The earlier arguments remain in [Bounds](Bounds.lean) and [Tighter](Tighter.lean).

## Quadrilateral

[Quad.p4_tight](Precision.lean) proves

```text
0.126493723960228 < p₄ < 0.126493723960231.
```

The width is 3·10⁻¹⁵ and both endpoints round to **0.12649372396023** at 14 places. The source's 48-place result is inside. The earlier degree-five trial gave (0.12649372382, 0.12649372408). The library contains the improved degree-nine certificate.

Under the existing signed square-root transform set t = x². Away from the null coordinate planes the one-dimensional factor satisfies D(x)²(exp(t)−1) = t. [Nonic](Nonic.lean) uses the first ten coefficients of the source function h(t/2) to form P. It proves P ≥ 0 and brackets t between P²(exp(t)−1) and (P+10⁻⁹ t¹⁰)²(exp(t)−1) on [0,1/2]. This uses the exponential bounds with 14 terms and comparisons t^(i+1) ≤ tⁱ/2 for i = 11 through 33. Each factor is ≤ 1, so the product error is at most 10⁻⁹∑ xᵢ²⁰.

[Ball](Ball.lean) integrates every even monomial using one-coordinate integration and cyclic symmetry. [Convolution](Convolution.lean) implements the finite polynomial formula for any coefficient function, then checks a 10 by 10 convolution and a 19 by 10 convolution, 290 scalar products in total, with 28 resulting coefficients. `rad_tight` uses 15 exponential terms and the Mathlib π bounds to prove 0.69507478053874238 < √(2 log(4/π)) < 0.69507478053874239. Signed rational endpoint evaluation finishes the proof.

[Cauchy](Cauchy.lean) also handles the complex series argument independently. The analytic divided difference of exp at zero gives g(z). At |2z| ≤ 1 the exponential remainder through the cubic gives |g−1| ≤ 3/4. The principal inverse square root is holomorphic there and bounded by 2. The Cauchy derivative bound and the geometric tail give ≤ 2/2ᴺ on |z| ≤ 1/4. `auxH_real` identifies it with D(x) at z = x²/2 for x ≠ 0. `product_tail` proves the source's three-factor error for all N on the transformed domain off the coordinate planes. No degree-160 polynomial is expanded.

## Other source results

* **Sampling.** [Sampling](Sampling.lean) uses the product of unit exponential densities. At fixed sum u, translation of the first coordinate and scaling of the other k coordinates contribute (u/turn)ᵏ. The constant cancels by normalization. The possible zero denominator has measure zero. [Bisection](Bisection.lean) proves the bracket width (cap−1)/2ʲ, also when the cap is the endpoint, and bounds the loss in the m-th power by mRᵐ/2ʲ. This includes j = 38.
* **Geometry.** [Geometry](Geometry.lean) reconstructs sorted points by the stated barycentric weights. [Cones](Cones.lean) sends exponential coordinates to the ordered cone by the upper triangular map x ↦ (∑_{j≥i} xⱼ/(j+1))ᵢ with zero-based indices. It preserves the sum, has determinant 1/n!, and permutations partition the orthant up to null ties. Thus normalized sorted coordinates really have the stated simplex law for the symmetric event. [Halves](Halves.lean) moves half of coordinate i to j. The two complementary regions cover the orthant, overlap only at a tie, and each map has determinant 1/2. [MeshLaw](MeshLaw.lean) transports this identity to arbitrary subsimplices and measurable test sets.
* **Fraction recurrence.** [Fraction](Fraction.lean) computes the positive fraction V by splitting a residual/free-coordinate edge at an arbitrary interior point and dropping a zero vertex by slicing. For a ≤ 0 < b the weights are b/(b−a) and −a/(b−a). There is no division by zero. `fraction_zero` and `fraction_one` supply the bases. [Margins](Margins.lean) checks the four reference outputs 1/2, 2/3, 7/8 and 0, as well as the maximum-error propagation of the convex combination.
* **Convergence.** [Boundary](Boundary.lean) uses the last-pair cosine formula to reduce a level-set fiber to at most two points. The extended score has null zero set and the probability of its shrinking band tends to zero. [Geometry](Geometry.lean) proves differentiability at the join and the π² Lipschitz bound on the derivative. [Shrink](Shrink.lean) uses the median identity and a count of long edges to prove squared diameter at most (3/4)ʲD after j·choose(n,2) steps. [Accuracy](Accuracy.lean) bounds distances to the centroid by this same squared diameter bound.
* **Rounded tree.** [Leaves](Leaves.lean) bounds the difference of the two affine scores by r = π²D/2 + 2e when D bounds squared distances and e bounds each ordinate error. The corresponding positive fractions lie between the exact fractions above levels r and −r and bracket the desired fraction. [Tree](Tree.lean) propagates this statement along two-child averages. With M = 2^(d+20), take e = 3/M and allow 1/M rounding per endpoint per level, giving (d+1)/M accumulated error. `Run.stop` requires proof of an exact value for an early exit. `run_exists` constructs full runs by longest-edge selection, centroid estimates and explicit grid rounding without using that exit. `target` proves the tolerance for **every** admissible sufficiently deep run. `arbitrary_accuracy` gives existence of endpoints on this grid for every sufficiently large depth and every ε > 0, for n ≥ 2. The three small cases already have exact answers.
* **Finite tests.** The formal weight check solves five triangular polynomial equations for the five displayed s weights, with uniqueness. The coefficient arithmetic uses `ring`. The scalar tests in lines 12–45 of [check.py](../../../verify/certificates/check.py) include both endpoints of the H estimate, a ten-step Horner error recurrence, factorials through 23, the exact rational representing the stored π, six aggregate rounding margins and four reference fractions. The arithmetic is over exact reals and rationals.

## What remains outside the proof

1. `every_order` proves existence of the entire asymptotic expansion. `third_order` identifies the displayed bracket through m⁻³. The separate `five_weights` calculation checks the formal coefficient equations for s only. It does not identify the two further **averaged** polynomials printed for m⁻⁴ and m⁻⁵ in [coefficients.txt](../../../verify/certificates/coefficients.txt). The proof of existence extracts limits, so this identification still requires a bridge from the symbolic weighted recurrence through the moment average to those limits. I would next prove a finite weighted truncation lemma with a remainder in S₉ and compute the contributing mixed moments with `partition_formula`.
2. The table proof gives bounds for every requested n, with no claim of optimality. Its main losses at small n are the cubic majorant away from zero and Jensen's inequality. A next refinement is to condition on the largest complementary coordinate and integrate higher moments of the remaining simplex before applying the power inequality. The displayed 12-place source endpoints are external computation, with varying enclosure widths. Agreement is a consistency check only.
3. The real-number model proves the sampling identity, cuts, rounding propagation and convergence. No Lean theorem identifies the particular NumPy random draws, the compiled in-place dynamic program, actual Arb retry behavior or the C++ floating-point trace with that model. In particular the proof of the numerical budgets assumes the local arithmetic estimates. Proving the local estimates from machine semantics needs a binary64 rounding model including subnormals, the trigonometric evaluation and the exact compilation assumptions. An independently checkable rational certificate would avoid dependence on those semantics.
4. The exclusions in the task rule out direct replay of the 813,627,483 nodes and degree-160 / 300-bit Arb computation. The source's 48 decimal places, table run counts, output files, timings, exploratory sample means and standard errors are not Lean-certified. The previous round's external run records remain in the folder. I did not repeat the excluded computations. No mathematical contradiction was found in the supplied solution or the original theorems.

## Round 1 record

The following table and proof guide describe the starting point only. The results above supersede its partial coverage entries. The original simulation and external reruns belong to round 1.

| Item | Theorem names | Status | Axioms |
|---|---|---|---|
| 1. Product law, measurability and probability contract | `model`, `iid_eq`, `ae_cube`, `measurable_area` | Proved | A |
| 1. Ordered vertices, area and circular gaps | `polygon_labels`, `circular_order`, `full_sum`, `area_gaps`, `area_circular` | Proved | A |
| 2. Three zero cases | `p_one`, `p_two`, `p_three` | Proved | A |
| 3. Rotation, sorting and uniform gap law | `rest_law`, `sorted_volume`, `det_diff`, `gap_law`, `gap_pushforward` | Proved | A |
| 3. Finite expression | `simplex_probability`, `slice_length`, `fiber`, `finite_integral` | Proved | A |
| 4. Semicircle obstruction and exact probability | `semicircle_failure`, `semicircle_probability` | Proved | A |
| 4. Largest gap and radial endpoint | `exchange_law`, `largest_sector`, `radial_strict`, `R_spec`, `R_iff`, `measurable_R`, `largest_gap` | Proved | A |
| 4. Estimates (1), (2) and numerical consequence | `key_estimate`, `marginal`, `max_tail`, `layer_moment`, `moment_lt`, `uniform_bound`, `five_nines` | Proved | A |
| 4. Leading equivalent and first relative correction | `asymptotic`, `second_order` | Proved | A |
| 4. Higher coefficients, general partition formula and all-order expansion | `moment_three`, `moment_four` cover the moments used here | Partial, higher orders not attempted | A for those moments |
| 5. Quadrilateral probability | `Quad.product`, `Quad.p4_domain`, `Quad.jacobian`, `Quad.J_interval`, `Quad.p4_interval` | Proved for the strict interval (0.12623, 0.12667) | A |
| 5. Degree-160 and Arb certificate to 48 decimal places | No Lean theorem | Not attempted in Lean | — |
| 5. General subdivision certificates, 5 through 25 | `Envelope.event_preserved`, `Envelope.tangent`, `Envelope.affine_bounds` | Partial, analytic bounds proved, no table row certified in Lean | A for the analytic results |

### Computation and conjecture

I simulated raw independent angles with seed 2388421, sorted them and tested the signed circular sine sum. The wraparound sine is unchanged by adding a turn. Each row used 100,000 samples. [Raw output](simulation.txt) gives the sample size parameter, success count and estimated failure ratio.

```sh
python3 -B LeanProofs/NgonHalfDisc/explore.py
```

| n | Successful trials | Estimated p |
|---:|---:|---:|
| 1 | 0 | 0 |
| 2 | 0 | 0 |
| 3 | 0 | 0 |
| 4 | 12522 | 0.12522 |
| 5 | 39174 | 0.39174 |
| 6 | 62977 | 0.62977 |
| 10 | 96824 | 0.96824 |
| 15 | 99867 | 0.99867 |

The finite-sample experiment suggests the first three zeros and a positive fourth case. Direct simulation has few failures for large n. The asymptotic conjecture tested here comes from the supplied solution. With m = n−1, the ratio of failure probability to n/2^m tends to one, and m times its excess over one tends to π²/2. Both limits are proved in Lean.

### Proof guide

1. [Model](Model.lean) and [Contract](Contract.lean) take angles in radians with normalized Lebesgue law on [0,2π). Label zero starts the circuit. The lifted angles after subtracting that label and reducing modulo one turn are sorted. The area convention is the absolute shoelace determinant sum divided by two, as in the source. The proof evaluates the determinants and proves nonnegativity of the signed sum, including a possible negative last term. This does not include a separate equivalence with planar Lebesgue measure of a convex hull. For up to three points, the absolute sine sum is at most three, strictly less than π.
2. [Law](Law.lean) splits a rotation into two translations and uses the product law. Coordinate permutations preserve volume. Distinct sorting orders overlap only on null hyperplanes. Differencing has a triangular matrix with determinant one. The law on the first m gaps is m!/(2π)^m times restricted volume on nonnegative coordinates with sum strictly below 2π. The residual gap appears first in `full`, a cyclic shift. [Integral](Integral.lean) takes k = n−2, integrates out a free coordinate together with the residual gap, and computes the slice length using the strict cosine test. The width at t = 2π is zero. The theorem holds for every k, in particular k ≥ 2.
3. [Symmetry](Symmetry.lean) exchanges the residual coordinate with a free one using an affine involution. Ties have zero mass. [Radius](Radius.lean) and [Identity](Identity.lean) take k = n−2 and m = k+1. Under `law k`, the vector `X y` is the full vector divided by 2π. The endpoint is the cap if the cap fails and otherwise the unique threshold root by strict monotonicity. Slicing at complementary angle u gives a scale factor (u/(2π))^k and integration from zero to πR gives the largest-gap identity. This calculation directly integrates the radial density.
4. [Estimate](Estimate.lean) uses the sine chord through 3π/5, then the cubic deficit. [Tail](Tail.lean) scales the simplex to obtain the marginal tail and uses a union bound and Fubini. [Uniform](Uniform.lean) splits the integral at 1/16 as in the source. The upper integral uses the polynomial inequality obtained by squaring the endpoint bound for H. The final geometric estimate starts at m = 25.
5. [Moments](Moments.lean), [Expansion](Expansion.lean) and [Limit](Limit.lean) give a shorter proof for the requested correction. Write s = R−1 and S_j = ∑ X_i^j. Taylor inequalities give
   `π² S₃/12 − 480 S₄ ≤ s ≤ π² S₃/12 + 40 S₄`.
   On capped rays the lower estimate follows from Z > 3/7. Integrating marginal tails gives E S₃ = 6/((m+1)(m+2)) and E S₄ = 24/((m+1)(m+2)(m+3)). Thus B = m² E s tends to π²/2. For any fixed 0 < d ≤ 2/5, truncate at s = d/m. Bernoulli's inequality and the geometric sum bound give
   `B ≤ m(E R^m − 1) ≤ exp(d) B + 8 C(d)/(m−1)`,
   where C(d) = 8!/(d/50)^4. The last term uses the source's H bound, H ≤ 1−√s/5, and the eighth term of the exponential series. Sending m to infinity and then d to zero proves the correction and the equivalent. No higher-order formal series is needed.
6. [Quad](Quad.lean) proves the determinant-four change of variables and exact cosine-product domain. [Transform](Transform.lean) takes signed square roots of twice the source's log-cosine variables. This gives a ball of radius √(2 log(4/π)). Coordinate planes are removed only on null sets, and the Jacobian is proved by differentiation. [Enclosure](Enclosure.lean) bounds the Jacobian product between 1−t/4 and 1−t/4+t²/32, with t the squared radius of the integration point. [Numeric](Numeric.lean) integrates these polynomials radially using the three-dimensional ball volume. This is an independent lower-precision certificate.
7. [Envelope](Envelope.lean) proves the event-preserving extension in units of π, a global tangent bound and the interpolating lower bound for every convex combination.


### Archived external evidence

The original [rerun.txt](rerun.txt) and [checks.txt](checks.txt) record the round 1 comparisons with the C++ table and Arb output. Neither file is imported by the proofs.
