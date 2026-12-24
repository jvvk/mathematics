# Root multiplicities of hypothetical Casas-Alvero counterexamples: degree twenty and the degrees 8p^a

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="680" alt="A row of nineteen boxes numbered 1 to 19, the possible multiplicities of a root of a degree-20 Casas-Alvero counterexample. Boxes 11 to 19 are pale grey, excluded before by Massri; boxes 7 to 10 are copper, excluded by this paper; boxes 1 to 6 are white, still possible."></p>

<p align="center"><b>In degree 20, the smallest open degree of the Casas-Alvero conjecture, every root of a counterexample has multiplicity at most 6 (previously 10). Also a uniform bound M &le; d - GQ for every prime power Q exactly dividing d, and M &le; d/2 in the degrees 8p^a outside fourteen primes.</b><br><sub>Casas-Alvero conjecture (open) · new partial results · computer-assisted, two independent implementations, not formalised</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The Casas-Alvero conjecture (2001) says that a complex polynomial of degree $`d`$ which shares a root with each of its
derivatives of orders $`1,\dots,d-1`$ is a power of a linear polynomial. It is known when $`d`$ is a prime power or
twice one (Graf von Bothmer, Labs, Schicho and van de Woestijne 2007, recast with valuations by Draisma and de Jong
2011) and in a few further
degrees, among them 12 (Castryck, Laterveer and Ounaïes 2014); the smallest open degree is 20. Massri showed that a
root of a degree-20 counterexample has multiplicity at most 10.

This paper bounds the multiplicity $`M`$ of a root of a hypothetical counterexample:

1. **Theorem A.** For every prime power $`Q=q^e`$ exactly dividing $`d`$ with $`d\ne Q`$, $`M\le d-GQ`$ with an
   explicit $`G\in\{2,\tfrac52,3,\tfrac{10}3,4,5,\tfrac{26}5,6\}`$ depending on $`q`$ and on $`d/Q`$ modulo $`q^2`$.
   In particular $`d-M`$ is at least twice the largest prime power dividing $`d`$. The row $`r=1`$ of the table is due to
   Shen and the case $`G=1`$ to Castryck, Laterveer and Ounaïes; the other rows are new.
2. **Theorem B.** In degree 20 every root of a counterexample has multiplicity at most 6.
3. **Theorem C.** In every degree $`8p^a`$ with $`p`$ outside an explicit set of fourteen primes
   ($`3,5,7,11,17,23,43,47,149,257,2287,2417,33767,72053`$), every root has multiplicity at most $`d/2`$. The headline
   overlaps the degree-eight bad-prime computation of Yan, Zhao, Wang, Gan and Huang (Zenodo, 28 November 2026), which
   the paper credits; the proof route here is different.

Theorem B is computer-assisted. Reductions at the primes 2, 5, 17 and 19 cut the problem to a finite case analysis
(26 numbered Checks), and every Check was computed by two implementations that share no code: the first in Singular
and Python with python-flint, the second with msolve, python-flint and Singular, organised differently. The second is
mutation-tested: 19 suites of deliberately wrong variants, 36 mutants, all rejected.

Preprint v1, 13 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25166146](https://doi.org/10.5281/zenodo.25166146); tag `casas-alvero-degree-twenty-v1`. Hexagon: [2612.04894](https://hexagonmath.org/2612.04894).
Nothing here is formalised in a proof assistant: the computations are certified by the two implementations and the
mutation tests. The proofs of Theorems A, B and C, the case analysis and the first implementation were found by Codex
(OpenAI) in six working sessions from a statement of the problem by the author. Claude (Anthropic) searched the
literature, re-derived every hand argument, wrote the second, independent implementation and its mutation tests, found
the corrections listed in Section 10 of the paper, and drafted the text. Codex refereed the paper and then checked each
of four rounds of fixes. The author directed the work and is responsible for the content.

## Contents

- `paper/casas20.tex`, `paper/casas20.pdf`: the paper (26 pages).
- `verify/MANIFEST.md`: for every Check, the programs of both implementations, command lines, outputs, external tools
  and mutation suite; the reproduction sequence; and the records, with errata.
- `verify/thmC_numbers.py`: recomputes every number in the proof of Theorem C (prints PASS).
- `verify/witness25.py`: checks the degree-20 polynomial of the introduction modulo 25 (prints PASS).
- `verify/checks/codex-route-r4/` (driver `reproduce.py`) and `verify/checks/codex-route-r5-general/` (Theorem C): the
  first implementation.
- `verify/checks/claude-check-*`: the second implementation, one folder per part of the proof, with archived outputs.
- `verify/checks/mutants/`: the mutation suites (TOML), the runner `mutate.py`, `goldcheck.py` and `run_all.sh`.
- `verify/visual.py`: the header picture.

## Reproduce

```sh
cd verify && python3 thmC_numbers.py && python3 witness25.py
cd checks/claude-check-ref && python3 labels_all.py      # the label and set counts of Check 2 (about a minute)
cd ../mutants && sh run_all.sh                           # all 19 mutation suites (about five minutes)
cd ../../../paper && latexmk -pdf casas20.tex
```

Python 3 with SymPy and python-flint; Singular 4 and msolve for the checks. The full reproduction of every Check, some
runs taking tens of minutes, is the numbered sequence in `verify/MANIFEST.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS) and the code under the [MIT licence](../LICENSE-CODE).
