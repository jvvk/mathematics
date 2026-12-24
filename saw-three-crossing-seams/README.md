# A lower bound for the square-lattice connective constant from three-crossing seams

<!-- visual:start -->
<p align="center"><b>The connective constant of the square lattice satisfies μ &gt; 2.63278.</b><br><sub>Self-avoiding walks on Z² · previous refereed bound 2.625622 (Jensen 2004) · numerical estimate 2.638159 (Jacobsen, Scullard and Guttmann 2016) · Kesten's irreducible-bridge renewal extended by chains of three-crossing seams</sub></p>

<p align="center"><sub><a href="proof.md">proof</a> · <a href="programs">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let c_n be the number of n-step self-avoiding walks on the square lattice from the origin, and μ = lim c_n^(1/n)
the connective constant. Then μ > 2^64 / 7006564951765643774 > 2.63278. Bridges of width up to 17 are counted
exactly by strip transfer matrices; longer bridges are cut at a uniquely chosen chain of seams (cuts crossed by
exactly three edges), and the seam-to-seam weights form a positive operator on 2304 gap pairs. A positive integer
trial vector w with w < V + Kw entrywise then shows that the irreducible-bridge weight exceeds one.

Preprint v3, 13 December 2026 (v1 and v2: 13 December 2026); not peer reviewed. Zenodo: [doi:10.5281/zenodo.25169303](https://doi.org/10.5281/zenodo.25169303), identical to this folder at tag `saw-three-crossing-seams-v3`; this summary was added after the deposit. The bound is recorded in Tao's optimization-problems list (constant 38a, pull request #789). Prepared with AI assistance.


Vamshi Jandhyala, 13 December 2026. Version 3, unrefereed. The theorem, certificate and Lean formalisation are
unchanged from version 2; version 3 fixes a file path in the replay script (see Changes).

## Result

Let c_n be the number of n-step self-avoiding walks on the square lattice starting at the origin, and
mu = lim c_n^(1/n) the connective constant. Then

    mu > 9223372036854775808 / 3503282475882821887 = 2^64 / 7006564951765643774 > 2.63278.

The best rigorous lower bound in the refereed literature is 2.625622 (Jensen, J. Phys. A 37 (2004) 11521).
The numerical estimate is mu = 2.63815853032790(3) (Jacobsen, Scullard and Guttmann, J. Phys. A 49 (2016) 494004).

## Method

Kesten's irreducible-bridge renewal gives mu > 1/x as soon as the total weight of irreducible bridges at
fugacity x exceeds one. Bridges of width up to M = 17 are counted directly by strip transfer matrices with no
truncation in height or length. Longer bridges are reached through seams: cuts crossed by exactly three edges
whose two row gaps lie in 1..G, with G = 48. A bridge is cut at a uniquely selected chain of seams, so no bridge
is counted twice. The pieces between seams are one-to-three, three-to-three and three-to-one strip
configurations, glued by matching gap pairs; their weights form a vector V (starts, from span s = 7) and a
positive operator K (seam-to-seam steps of distance up to D = 10) on the 48 x 48 = 2304 gap pairs. A positive
integer vector w with w < V + K w entrywise implies that the irreducible weight exceeds one at x, with no spectral
assumption. The full argument is in `proof.md`.

## Contents

| Path | What it is |
|---|---|
| `proof.md` | The proof: decomposition, transport between seams, seam chains, the subsolution lemma, the integer programs and what they check, the certified instance |
| `certificate/certificate48.txt` | Exact integer certificate: width intervals, start and gain intervals, scale, factor, final inequality |
| `certificate/trial48.txt` | The positive trial vector, 2304 integers, bottom-gap-major order |
| `programs/` | `triple.cpp` (with `round1/check.cpp`) and `kernel.cpp`: integer strip transfers with outward rounding; `collect.py`, `verify.py`: exact verifier in Python integers; `runcheck.sh`, `replay.sh`: full replay; `small.py`, `reference.py`: small-width cross-checks; `GUIDE.md`: how to run |
| `lean/` | Lean 4 / Mathlib v4.36.0 formalisation of the argument (51 modules), the explicit tables it checks, the table generator and a mutation suite |
| `audit/` | An independent audit of every proof step and of the integer code, with an uncached replay |

## Verification

1. **Exact verifier.** `sh programs/replay.sh` recomputes every strip weight from scratch (no cached numbers) and
   compares the output byte for byte with `certificate/certificate48.txt`. It needs a C++17 compiler with unsigned
   128-bit integers, Python 3, several GB of memory and a few hours on four threads.
2. **Independent audit** (`audit/`). Every step of `proof.md` was audited and found valid, the programs were
   audited for rounding direction and overflow, and an uncached replay (34/34 width tables, 220/220 kernel
   evaluations) reproduced the certificate exactly: SHA-256
   `5c7d955f739302dc500998b4fcc1157133305077f4050af259a1c438d7013382`. Separate implementations checked small
   cases: direct enumeration of 2,525,597 paths, 122,850 seam-pattern tests, irreducible bridge counts through
   length 15. All 2304 component inequalities hold strictly (minimum slack 39981395150000). The audit notes
   record two packaging gaps in the folder it received (`runcheck.sh` and `round1/check.cpp`); both files are
   included here, and the audit rebuilt against the original include.
3. **Lean** (`lean/`). `SawBound.mu_gt` proves
   `(9223372036854775808 / 3503282475882821887 : ℝ) < mu` from a hypothesis `ComputedFacts`, where `mu` is the
   limsup of c_n^(1/n) and c_n counts self-avoiding walks defined in Lean. Proved in Lean: existence of the limit,
   the bridge decomposition, the seam-chain selection and its uniqueness, the subsolution lemma, the strict
   conclusion, and every numerical step derived from the strip weights: the start and distance gains, all 2304
   component inequalities for the explicit trial vectors (stored in `lean/SawBound/Tables.lean`), the exact minimum
   slack 39981395150000, maximality of the scaling factor, and the final surplus.
   `ComputedFacts` now states only the raw outputs of the two strip programs, entry by entry: interval bounds on the
   17 bridge weights and the 39,168 half-strip weights from `triple.cpp`, and on the 253,440 operator-image entries
   from `kernel.cpp` applied to the explicit trial inputs. These are not proved in Lean, and no walk enumeration
   runs in Lean. The integer checks use `decide` on closed arithmetic over packed tables; there is no `sorry` and no
   `native_decide`, and `#print axioms` for `mu_gt`, `decimal_gt`, `Pack.exact_slack` and `Pack.factor_maximal`
   gives `propext, Classical.choice, Quot.sound`.
   Build: `zsh check.sh all` inside `lean/` (Lean v4.36.0, Mathlib v4.36.0); about three minutes on a laptop
   once Mathlib is available. `python3 -B make_tables.py --check` regenerates the three table modules from
   `tables48/` and `given/r2code/checked48/` and confirms them byte for byte, together with the certificate.
   Mutation test: `python3 -I mutation/mutate.py mutation/mutants.toml` after a build plants ten false claims (the
   headline fraction, 2.63279, certificate endpoints, the minimum slack, the tight component, the start and gain
   endpoints, the exact slack, the point check); all ten are rejected and the untouched files pass
   (`mutation/mutation-run.log`). `lean/NOTICE.md` credits the MIT-licensed definitions adapted from
   V. Plánočka's formalisation.

A second party reported a fresh replay of version 2 that reproduced the certificate byte for byte, built both Lean
versions and saw all ten mutants rejected (https://github.com/teorth/optimizationproblems/pull/789). What has not
been done: refereeing, and a Lean proof of the raw strip-weight intervals themselves.

## Changes

Version 3 (13 December 2026): `programs/runcheck.sh` now reads `trial48.txt` and `certificate48.txt` from
`certificate/`, where the archive stores them. In versions 1 and 2 it looked for them in `programs/`, so
`sh programs/replay.sh` stopped at the verification step on an unmodified archive; copying the two files into
`programs/` was a working substitute. No other file changed apart from this README.

Version 2 (13 December 2026): Lean formalisation extended from 37 to 51 modules. Version 1 assumed the start and
distance gains, finiteness of the strip weights, and the existence of a trial vector satisfying the component
inequalities; all of these are now proved in Lean from the raw program outputs. The statement of `mu_gt`, the
definitions of `mu` and c_n, the proof, the programs and the certificate are unchanged.

## Licence

Text and data CC BY 4.0. Programs and Lean code MIT.

Prepared with AI assistance.
