# verify/

Every proof check exits nonzero on failure, and every checker has a mutation suite (wrong versions of the
claims, each of which must be rejected; run with the `mutate.py` copy in the same folder). A mutant counts as
rejected only when the check fails with an assertion diagnostic; a build error, crash or other exception is
inconclusive and fails the suite.

## Proof checks

| File | Supports | What it asserts |
|---|---|---|
| `local_formulas.py` | Lemmas 3.1–3.4 | the contact identity symbolically (SymPy), and the edge, reflection, rhombus and triangle formulas against direct Euclidean placement at h = 0.08, 0.05, 0.02, 0.01 (3000 random edges per rate, valid configurations counted and asserted, residual below 1e-10). Mutants: `local_formulas_mutants.toml` (7). |
| `seed_admissible.py` | Definition 2.1 | builds the seed F(β, 0) and asserts that its disks and periodic images do not overlap for 0.40 ≤ β ≤ 0.52, h ≤ 0.2 (ratio above 1.03) and at β = 9/20 at the Theorem B rates (above 1.42), and that they do overlap at β = 0.52, h = 1.9. Mutants: `seed_mutants.toml` (3). |
| `certificate/cert.cpp`, `fast.cpp`, `cert3.cpp` | Theorem B at h = 2/25, 1/20, 1/50 | MPFR certificates (768, 1280 and 2048 bits). Each builds formal rhombus and triangle cells from the seed, carries a rigorous angular error bound on every edge, checks every rhombus angle, output sign and steep-side rectangle test, and prints the forced triangles of two consecutive stages in an upward and a downward patch. Program assertions abort on any failed local test. |
| `certificate/run_cert.sh`, `check_cert.py` | Theorem B | builds one program, runs both patches and asserts: no failed rectangle test, positive margins, nonempty forced sets, a later-stage triangle forced below an earlier-stage one after the error allowances (relative 2e-5 on depths, 0.011 on Y), both targets above the cutoff of the counting argument, and the largest angular error (multiplier times the program's fresh allowance B) at least a thousand times below the rhombus margin and the flag-threshold slack. Mutants: `certificate/mutants.toml` (6). |
| `certificate/*-high.txt`, `*-low.txt` | Table 2 | the recorded outputs; an independent rebuild reproduced all six byte for byte (checksums in the folder README). |
| `phase/phase_bound.py`, `phase/check_phase.py` | Theorem C, Table 1 | interval evaluation of the integrals and the circle construction of Section 5; `check_phase.py` asserts the cut words of Table 1, recomputes Q from each word independently, and asserts the limits 2√3/7, √3/2 and 7√3/(2√129). Mutants: `phase/mutants.toml` (2). |

## Independent checks and measurements

| File | Supports | What it asserts |
|---|---|---|
| `desync_euclid.cpp` | Figure 1; independent check of Proposition 5.2 | a Euclidean simulator sharing no code with the certificates or the phase computation. It places each disk at the lowest local candidate on the current front and checks overlap against nearby front disks (an illustration, not a global search). Each disk is tested at its nearest periodic image, which is exact because the program asserts every contact radius is below half the circumference (exit 5 otherwise). Exit 3 on a pentagon or sign failure (including a rhombus apex not above both parents), exit 4 if a completed stage has the wrong triangle count or the step cap ends the run first. Build: `clang++ -O3 -std=c++17 desync_euclid.cpp -o desync_euclid`; run `desync_euclid 0.45 <h> <stages>`. |
| `desync_euclid_h*.txt` | Figure 1 | outputs at h = 0.08, 0.05, 0.02 to stage 27 (the plotted data in `../paper/data/`). |
| `phase/desync_ph_*.txt`, `phase/check_quantisation.py` | Section 5, independent check | simulator outputs at ten rates between 9e-5 and 2e-4; the script first validates each run (header rate equal to the file's rate, no failure, Fibonacci counts, no overlap flag), then asserts that W₃/h and W₄/h are within 0.05 of integer multiples of √3/14 and √3/(2√129), with Q ∈ {4, 6, 7} and {7, 10, 11, 12}. Mutants: `phase/quantisation_mutants.toml` (6). |
| `drift/rates.cpp`, `rates.txt`, `decompose.cpp`, `decompose.txt` | Section 7, Figure 6, Table 3 | binary64 measurements of the drift (not proofs). |
| `drift/check_drift.py` | Section 7 | asserts the fitted exponents 1.67, 1.76, 1.85, the median 1.17, the rough-rule stage counts, Table 3 and the retained-fraction range 7.5–21.7 percent from the recorded outputs. Mutants: `drift/mutants.toml` (5). |

## Working notes

`notes/finite.md` (Theorem A, including the other seed convention of Remark 4.8), `notes/forcing.md` (forcing,
stage certification and error analysis at h = 2/25 and 1/20) and `notes/drift.md` (Part I: Theorem C; Part II:
the certificate and error analysis at h = 1/50; Part III: an unproved conditional estimate) are the working
notes of the proof rounds. The paper is the authoritative statement; Appendix B summarises the error analysis.
