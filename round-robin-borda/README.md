# Optimal picking orders for any number of agents under Borda scoring

[Paper](paper/roundrobin.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25331230) (v1: [doi:10.5281/zenodo.25305851](https://doi.org/10.5281/zenodo.25305851)) · [GitHub tag round-robin-borda-v2](https://github.com/jvvk/mathematics/tree/round-robin-borda-v2/round-robin-borda) · [Hexagon 2612.03477](https://hexagonmath.org/2612.03477)

Preprint v2, 17 December 2026 (v1: 16 December 2026). Not peer reviewed. Contributed by Vamshi Jandhyala.

Version 2 credits Bouveret and Lang (IJCAI 2011) for the question and their computations for three agents, adds related work, corrects the references, reads the key identities in words, and adds a Lean mutation suite and a direct-play recheck. Theorems and proofs are unchanged.

<!-- visual:start -->
| First three turns | Next three turns | Expected total Borda score |
|:---:|:---:|---:|
| A B C | **A B C** | **1288/45** |
| A B C | C B A | 2567/90 |

Repeating the order beats reversing it by exactly one tenth of a point.
<!-- visual:end -->

## Result

A fixed draft order maximises expected total Borda welfare exactly when it is a prefix of a repeated permutation. This holds for any number of agents and goods under independent uniform rankings and sincere choices. The result answers, in the sincere Borda setting, the question of [Bouveret and Lang (IJCAI 2011)](https://doi.org/10.5591/978-1-57735-516-8/IJCAI11-024), who found strict alternation optimal in their computations for two and three agents and asked whether it holds for every number of agents and items. [Kalinowski, Narodytska and Walsh (IJCAI 2013)](https://www.ijcai.org/Proceedings/13/Papers/043.pdf#page=6) proved the two-agent case and asked again in Section 7; [Walsh (IJCAI 2020)](https://doi.org/10.24963/ijcai.2020/691) lists three or more agents as open. Their conjecture for all convex scoring functions remains open.

After each pick, multiply the picker's state by r/(r+1), with r the number of items remaining before that pick. Starting from all ones, the sum of updated states times one more than the number of goods gives expected welfare. If an optimum skips a maximum, one of two exchanges improves it. A maximum should therefore always pick next, and each update moves that agent to the back of the queue.

## Contents and scope

- [Paper source](paper/roundrobin.tex) and [four-page PDF](paper/roundrobin.pdf). Section 4 gives paper proofs for additional scoring rules and continuous item values.
- [Lean source](lean/RoundRobin.lean) and [proof map](lean/README.md). Draft.optimal_iff_roundRobin covers the uniform average over all profiles and both directions of the Borda theorem. The [axiom report](lean/axiom-validation.txt) lists only standard axioms.
- [Tests](verify/check.py) enumerate rankings directly and check the optimal sets using an integer recurrence. [Independent calculation](verify/independent.py) uses random rank deletions. [Direct-play recheck](verify/recheck_example.py) shares no code with either: it plays the six-item example over every profile and checks the order-statistic identity of Section 4. [Recorded results](verify/all-results.txt) include negative controls. These are finite tests.
- OpenAI Codex developed the argument, wrote the manuscript, Lean proof and verification programs, and ran the checks. Anthropic Claude Opus 5.5 reviewed the argument, including the Section 4 extensions, ran the literature check and release audit, and made the version 2 revisions, the Lean mutation suite and the direct-play recheck. The author is responsible for the content.

## Reproduce

From this directory, use Python 3 for the exact tests and pdfLaTeX for the manuscript.

```sh
sh verify/run.sh
(cd paper && pdflatex -halt-on-error roundrobin.tex && pdflatex -halt-on-error roundrobin.tex)
```

With elan installed, the Lean project selects its pinned toolchain.

```sh
cd lean
lake exe cache get
lake build
lake env lean CheckClaims.lean
```

Negative controls, from the lean directory after `lake build`: `python3 -I scripts/mutate.py scripts/mutants.toml`. The [recorded run](lean/mutation-results.txt) rejected all eight single changes, each a wrong claim about the queue, the factors, the normalisation, the picker's choice or the score.

## Licence

The paper and prose are [CC BY 4.0](../LICENSE-PAPERS). Code is [MIT licensed](../LICENSE-CODE).
