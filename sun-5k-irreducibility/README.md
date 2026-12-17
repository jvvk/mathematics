# Partial sums of Σ (5k)!/k!⁵ xᵏ: irreducibility up to one million and no factors of small degree

[Paper](paper/sun5.pdf) · [GitHub tag sun-5k-irreducibility-v1](https://github.com/jvvk/mathematics/tree/sun-5k-irreducibility-v1/sun-5k-irreducibility)

Preprint v1, 17 December 2026. Not peer reviewed. Contributed by Vamshi Jandhyala. Zenodo: [doi:10.5281/zenodo.25338256](https://doi.org/10.5281/zenodo.25338256), identical to this folder at the tag `sun-5k-irreducibility-v1` (the archive is stored in two volumes; rejoin with `cat`). Hexagon: [2612.03537](https://hexagonmath.org/2612.03537).

<!-- visual:start -->
| What is proved about P_N(x) = Σ_{k≤N} (5k)!/k!⁵ xᵏ | Range |
|:---|:---|
| Irreducible over Q | every N ≤ 10⁶ |
| No factor of degree 1 to 17 | every N |
| A factor's degree d obeys the base-5 and base-2 digits of N | every N |
| Irreducible | N = 2^r, 5^r, 2·5^r |

Open: a split of some P_N with N > 10⁶ into two factors of degree at least 18.
<!-- visual:end -->

## Result

The numbers aₖ = (5k)!/k!⁵ (OEIS [A008978](https://oeis.org/A008978)) count the words that use each of five letters exactly k times. On 23 March 2013 Zhi-Wei Sun [conjectured in OEIS A000984](https://oeis.org/A000984) that Σ_{k≤N} (mk)!/k!^m xᵏ is irreducible over Q for every m ≥ 2 and N ≥ 1. The case m = 2, the central binomial coefficients, was proved by Wei in 2026; the cases m = 3, 4, 5 are open. This folder proves three partial results on the case m = 5 and leaves it open.

1. P_N is irreducible for every N ≤ 10⁶.
2. For every N, P_N has no factor over Q of degree at most 17.
3. If P_N has a factor of degree d, each base-5 digit of d is at most the matching digit of N, and is 0 or 2 where that digit of N is 2; a similar rule holds in base 2. So P_N is irreducible for N = 2^r, 5^r and 2·5^r.

The first two results reduce P_N modulo primes, where Lucas's theorem makes it a product of powers of two fixed polynomials. They combine this with a bound on the leading coefficient of a factor (every root lies just outside |x| = 1/3125) and a differential identity that caps how often a factor can repeat modulo p. The third result reads off the 5-adic and 2-adic Newton polygons of P_N, which follow the digits of N, and applies Ore's theorem. Section 6 of the paper explains why the method that settled the central binomial case does not apply here.

## Contents and scope

- [Paper source](paper/sun5.tex) and [twelve-page PDF](paper/sun5.pdf).
- [verify/run_all.py](verify/run_all.py) runs all fourteen steps in order, lists which result each one checks, and stops at the first failure. Each program's recorded output is the `.log` file with the same stem (cover.py → cover.log); ddf_tables.py writes ddf_tables.jsonl instead. gp exits 0 even after an error, so each `.gp` script ends with an explicit check and run_all.py requires its "check passed" line.
- Theorem 1.3 (degree at most 17) is checked for every d from 1 to 17 by two programs that share no code: [verify_degrees_17.py](verify/verify_degrees_17.py), and [ddf_tables.py](verify/ddf_tables.py) with [cover.py](verify/cover.py). [ddf_tables.jsonl](verify/ddf_tables.jsonl) is the table of factor degrees modulo 4,200 primes that cover.py reads (4.2 MB; too large for the Hexagon ancillary files, so it lives here).
- Theorem 1.2 for N ≤ 140,236 is checked by [verify_prime_intervals.py](verify/verify_prime_intervals.py) and [verify_prime_powers.py](verify/verify_prime_powers.py), and again by [recheck_ranges_1_2.py](verify/recheck_ranges_1_2.py), written separately, which also factors P_N over Z directly for N ≤ 200. For 140,237 ≤ N ≤ 10⁶ the check is [verify_million.py](verify/verify_million.py) alone; no second program covers that range yet.
- Theorem 1.4 (the digit rules) is checked against PARI/GP's p-adic factorisations for N ≤ 52 by [check_local_rules.py](verify/check_local_rules.py). Its negative controls, [check_local_rules_mutants.py](verify/check_local_rules_mutants.py), plant six wrong versions of the rules and identities; each was rejected by a failed assertion, and a crash or timeout would not count as a rejection ([log](verify/check_local_rules_mutants.log)).
- Section 6's claim that the 2-, 3- and 5-adic factorisations together leave a degree d ≥ 18 only at N = 159 (d = 30), for 18 ≤ N ≤ 178, is checked by [local_survivors.gp](verify/local_survivors.gp).
- These are certified computations with exact integer arithmetic, not a formal proof. There is no Lean formalisation.
- OpenAI Codex (codex-cli 0.177.3) found the proofs of Theorems 1.2 and 1.3 and wrote the verify_*.py and check_prime_windows.py programs, consulting Anthropic Claude Opus 5.5 and Claude Fable 5.2 on some steps. Claude Opus 5.5 ran the literature check, checked every proof, wrote the independent programs and the mutation test, found the Newton polygon proofs of Theorem 1.4 and the analysis of Section 6, and drafted the paper. Claude Fable 5.2 refereed the paper and programs before release. The author is responsible for the content.

## Reproduce

From this directory, with Python 3, python-flint 0.9.0, mpmath, sympy and PARI/GP 2.19 (gp on the path). The full run takes about three hours on an Apple M-series machine (step 2 uses three threads); `(cd verify && python3 run_all.py 3 6)` runs the four quick steps.

```sh
(cd verify && python3 run_all.py)
(cd paper && pdflatex -halt-on-error sun5.tex && pdflatex -halt-on-error sun5.tex)
```

## Licence

The paper and prose are [CC BY 4.0](../LICENSE-PAPERS). Code is [MIT licensed](../LICENSE-CODE).
