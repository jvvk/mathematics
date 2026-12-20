# Universal exponents for corner percolation with biased line labels

**16 December 2026.** The full probability model and Theorem 1 are verified by Lean. The result is a preprint and has not been peer reviewed.

[Paper](paper/corner.pdf) · [LaTeX](paper/corner.tex) · [Finite-scale supplement](paper/discrete.pdf) · [Target](lean/Target.lean) · [Combined Lean check](lean/audit.txt) · [Reproduction](README.md)

## What Lean checks

All names are in `Corner`. The combined build checks 207 source modules and the listed results against Lean 4.34.0 and Mathlib 4.34.0. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

| Result | Scope |
|---|---|
| `cylinder`, `law_pull`, `size_meas` | Infinite product law, lattice symmetries, measurable loop statistics |
| `finite_loops` | Almost surely all components simultaneously finite for arbitrary fixed biases in the open unit interval |
| `Loop.pair`, `Pair.unique`, `Pair.spanning`, `exact_odd` | Compatible excursion pairs, unique spanning component, parity of diameter |
| `Pair.classify`, `Pair.accounting` | Two classes of inner loops and exact deterministic accounting for all visits and traversals |
| `count_occupied`, `count_intensity` | Four-parity mass transport for fixed diameters, with weights 1 and inverse component size |
| `excursion_probability`, `pair_probability`, `loop_probability` | First-passage calculation, exact-height excursion probability and the probability of an oriented loop at a specified start and height |
| `pop_total` | Four times the vertex height distribution has total mass 4 |
| `visit_mean_sum`, `step_mean_sum`, `preCount_mean` | Exact expected vertex visits, edge traversals and total edge count over every duration |
| `weighted_erasure`, `Mesh.removed_mean`, `Mesh.allocation` | Independent length mark after deletion, phase factors and unique accounting of all inner loops |
| `Mesh.exact_deletion`, `Mesh.split_mass` | Identity (5) and the phase mass bound of four under the infinite product law |
| `Mesh.vertex_law`, `Mesh.origin_recurrence` | Identification of the phase sum with four times the height distribution at the origin and the scalar estimate (11) |
| `Mesh.origin_bound`, `Mesh.origin_alternative` | Unconditional pointwise and tail upper bounds for loop height and the two possible decay regimes |
| `tangent`, `windows`, `finite_window` | Uniform deterministic finite-scale obstruction for the supplementary argument |
| `Duration.macroscopic`, `rare_trace` | Opposing probability estimates on short paths spanning a macroscopic distance |
| `nonvanishing`, `sharp_height` | Exclusion of the faster decay regime and sharp two-sided point probabilities for height |
| `Bands.thin_loop`, `diameter_upper` | Independent outer increments bound large diameters at low heights, giving the sharp upper tail bound |
| `Bands.overflow_bound`, `Bands.square_lower` | Multiscale displacement estimate and sharp lower tail bound at square scales |
| `sharp_diameter`, `diameter_law` | Two-sided diameter tail for all sufficiently large integers and almost sure finiteness |
| `Duration.atom_order`, `Duration.shield_step`, `Duration.atom_ratio` | Ordering of same-parity passage probabilities and an explicit lower bound for the ratio at times two steps apart |
| `Duration.first_mass`, `Duration.first_upper`, `Duration.first_lower` | Exact first-leg mass and upper and lower estimates for all heights at least 10, with the admissible parity for the lower estimate |
| `Pair.transfer_crossing`, `Pair.fixed_mem` | With the transverse excursion and peak position fixed, changing the walk beyond the cut preserves membership on the unchanged side of the spanning loop |
| `Duration.Cut.forward` | Increasing the odd diameter by at most K h² at fixed height h ≥ 10, for either an origin loop or a fixed lower corner, costs at most a factor of 4 exp(256K) in probability |
| `Duration.cells_forward`, `Duration.spread` | Sum over a height set and compare exact-diameter mass with a tail on a fixed range of heights |
| `Duration.occupied_law` | Exact diameter mass at a vertex is of order n^(δ−5/2) on odd n |
| `Duration.corner_upper`, `Duration.corner_lower` | Uniform tail bounds at each fixed corner and a matching lower bound at (1,1) |
| `Duration.ticket_unit`, `Duration.mass_balance` | An inverse-size contribution from each vertex gives each anchored loop total weight one |
| `Duration.intensity_law` | Loop intensity of order n^(−5/2) on odd n |
| `full`, `exponents` | Almost sure finiteness, sharp diameter tail and mean-length exponent |

## Unconditional conclusions

Write H for the height and D for the maximum-norm diameter of the loop through the origin. With α = (5 − √17)/2 and γ = α/2, Lean proves P(H = h) ≍ h^(−1−α) and P(D > n) ≍ n^(−γ). Here ≍ means upper and lower bounds with positive constants that may depend on the biases. It does not assert convergence to a limiting constant.

The formal proof of nonvanishing uses the finite-scale strategy in the supplement. Under the faster decay hypothesis a counting argument forces short macroscopic loops with probability bounded away from zero. Compactness gives a finite range of scales at which every such path has a nearly straight piece. Independence on disjoint strips and exponential oscillation bounds make these paths arbitrarily rare along a sequence of lattice scales. This suffices for the contradiction.

For the diameter law, the formal proof bypasses conditioning on exact durations. If D > 16k and H ≤ T, one coordinate walk stays in a band of width T through a strip outside the central box of radius k. Membership in D > k is determined inside the box. Independent blocks of order T² steps give the contraction in `Bands.thin_loop`. Conversely, a loop of height at least 2u+2 and diameter at most n forces an even-index displacement of at least u before the walk passes the diameter. Splitting the interval into shells gives `Bands.overflow_bound`. Applied with u a sufficiently large multiple of √n, the resulting error is smaller than the height-band probability.

## Local passage probabilities

The estimates in [PassageBounds.lean](lean/PassageBounds.lean) are for a single leg. Write S for resistance at height h and F for flux at the effective bias. For a specified start and direction let Pₘ be the probability that the walk first reaches h at step m with all intermediate heights strictly between 0 and h. For h ≥ 10 and m ≥ 2, Lean proves

- h² S Pₘ ≤ exp(512) F 2⁻ʲ whenever tj ≤ m − 2 and tF ≥ S² for natural numbers t and j.
- K h² S Pₘ ≥ exp(−256K) F / 2 whenever m has the parity of h, (m − 1)F ≥ S², and m − 1 ≤ K h².

These bounds are unnormalized. The probability of a successful leg is F/S. The lower bound comes from comparing exact-step probabilities two steps apart using the square of the resistance barrier. It does not require spectral factorization. The upper bound has exponential decay on the diffusive scale. It does not include the additional short-duration factor in the paper's (18).

## Comparison at fixed height

[TicketSum.lean](lean/TicketSum.lean) proves the comparison for a loop containing the origin and for a loop with prescribed lower corner. For diameter n and height h ≥ 10, consider an extension to m ≥ n of the same parity with m − n ≤ K h². Fix one of the two axes of maximal extent and either the initial leg up to the first peak or the final leg from the last peak. For a loop through the origin, choose the leg whose change preserves the origin on the fixed side. The four choices cover all loops. For each choice the modified loop determines the cut, so different cuts do not cause overcounting. Comparing the independent leg probabilities gives the stated factor.

[Spread.lean](lean/Spread.lean) groups heights by j = ⌊k/h²⌋. For n > 16k, let P be the probability of diameter n within that group and Q the probability of diameter greater than 16k in the same group, under the same choice of mark. Lean proves

    exp(−512) k P ≤ 400 (j+1) Q.

The proof compares n with each n + 2i for i ≤ ⌊k/(100(j+1))⌋. For heights below 10 the only allowed i is zero, so the comparison at positive extension is never applied outside its range.

## Exact diameters

[BinSum](lean/BinSum.lean) and [LowerScale](lean/LowerScale.lean) convert a tail of order k^(−s) with geometric control at small heights into point masses of order n^(−s−1) on odd diameters. The lower estimate needs only one high-probability range of smaller diameters. For the origin, s = γ. For a fixed corner, s = 3/2. [LateAxis](lean/LateAxis.lean) bounds the duration of a climb and reflected return. [FourthPower](lean/FourthPower.lean) and [QuarticSum](lean/QuarticSum.lean) sum the resulting bounds over all positive heights. Disjoint choices in [CornerLower](lean/CornerLower.lean) give the lower estimate in one parity class. The four classes enter with equal weights in [MassBalance](lean/MassBalance.lean).

Since −1−γ + 5/2 = δ, dividing the two estimates proves the required mean length law. The code uses no results of the finite Python check.
