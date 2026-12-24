# A number and its square as sums of two consecutive squares, and de Jonquières' generalisation

<!-- visual:start -->
<p align="center"><b>5 is the only y > 1 such that y and y² are both sums of two consecutive squares, and de Jonquières' 1878 list for x² + t(x+1)² is wrong twice over.</b><br><sub>t = 17 and t = 77 also occur, t = 7 has two numbers · complete for t ≤ 150 · reduction in Lean, conics and Thue equations by PARI/GP</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

5 = 1² + 2² and 25 = 3² + 4². In 1878 de Jonquières claimed that 5 is the only number larger than 1 with this property, and that a number and its square can both be written as x² + t(x+1)² (t a positive integer, x an integer of either sign) only for t ∈ {1, 2, 4, 5, 7, 9}, with one number each. Dickson's *History* (Vol. II, p. 488) records that his proof covers only prime y and that like errors invalidate the generalisation.

- **Theorem 1.** If y = k² + (k+1)² and y² = m² + (m+1)², then y = 1 or y = 5.
- **Theorem 2.** For 1 ≤ t ≤ 150 the solutions with y > 1 are exactly: t = 1 (y = 5), 2 (41), 4 (89), 5 (29), 7 (11 and 781), 9 (13), 17 (21 and 441), 77 (309).
- **Theorem 3.** Both claims of de Jonquières fail: 21 = (−2)² + 17·1², 21² = 4² + 17·5²; 309 = 1² + 77·2², 309² = 34² + 77·35²; and 11, 781 are both solutions for t = 7.

The route: with g = gcd(z+1, y−1), z + 1 = gp and y − 1 = gq, the second equation becomes g((t+1)p² − q²) = 2(p+q), which forces L = (t+1)p² − q² to divide 2t. Each of the finitely many L gives a conic, and parametrising the conic leaves quartic Thue equations, solved unconditionally by PARI/GP. Theorem 1 also has a short proof by descent in Z[√2] and Z[√−2]. A direct search finds no further t up to 3000 (|x| ≤ 3000), nor up to 4·10⁵ with |x| ≤ 40; whether the list {1, 2, 4, 5, 7, 9, 17, 77} is complete is open.

Preprint v1, 24 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25599339](https://doi.org/10.5281/zenodo.25599339), identical to this folder at tag `consecutive-squares-jonquieres-v1`. Hexagon: [2612.07215](https://hexagonmath.org/2612.07215). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 1, Lemma 2 (the reduction), Theorem 3, each y of Table 1 is a solution, the identities of Section 2 | Lean 4 with Mathlib (`lean/`), standard axioms; 11 planted errors rejected |
| Theorem 1 (the Thue equation) | `verify/thue.gp`, PARI/GP unconditional Thue solver; brute force k ≤ 10⁶ |
| Theorem 2 (completeness for t ≤ 150) | `verify/fast.gp` (conics, descent, 1338 unconditional Thue solves), output `verify/checked.log`; `verify/certify.gp` (none of the congruence filters, no cache) agrees for t ≤ 150; both rest on PARI's Thue solver, which emits no independent certificate |
| Table 1 and the search beyond 150 | `verify/recheck.py`, Python standard library only, shares no code with the PARI programs; `verify/search.gp`, 150 < t ≤ 4·10⁵ with \|x\| ≤ 40 |
| Unique factorisation steps of Section 2 | hand proofs, citing Hardy and Wright, Ch. XIV |
| Planted errors in the programs | 14 mutants (3 + 4 + 7), all rejected |

## Contents

- `paper/`: `consecutive-squares-jonquieres.tex` and `consecutive-squares-jonquieres.pdf`.
- `verify/`: `README.md` there lists each command, what it checks and how long it takes.
- `lean/`: the Lean project; `lean/README.md` maps the paper's results to Lean names.

## Reproduce

```
cd paper && latexmk -pdf consecutive-squares-jonquieres.tex
cd ../verify
sh check.sh                                        # all four programs, about 7 minutes; passes only on ALL CHECKS PASS
python3 -I mutate.py mutants/thue.toml && python3 -I mutate.py mutants/recheck.toml && python3 -I mutate.py mutants/fast.toml   # optional, about 3 minutes
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
