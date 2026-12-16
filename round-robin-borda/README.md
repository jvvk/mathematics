# Optimal picking orders for any number of agents under Borda scoring

[Paper](paper/roundrobin.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25305851) · [GitHub tag round-robin-borda-v1](https://github.com/jvvk/mathematics/tree/round-robin-borda-v1/round-robin-borda)

Preprint v1, 16 December 2026. Not peer reviewed. Contributed by Vamshi Jandhyala.

<!-- visual:start -->
| First three turns | Next three turns | Expected total Borda score |
|:---:|:---:|---:|
| A B C | **A B C** | **1288/45** |
| A B C | C B A | 2567/90 |

Repeating the order beats reversing it by exactly one tenth of a point.
<!-- visual:end -->

## Result

A fixed draft order maximises expected total Borda welfare exactly when it is a prefix of a repeated permutation. This holds for any number of agents and goods under independent uniform rankings and sincere choices. The result answers the question in [Section 7 of Kalinowski, Narodytska and Walsh (IJCAI 2013)](https://www.ijcai.org/Proceedings/13/Papers/043.pdf#page=6) in the sincere Borda setting.

After each pick, multiply the picker's state by r/(r+1), with r the number of items remaining before that pick. Starting from all ones, the sum of updated states times one more than the number of goods gives expected welfare. If an optimum skips a maximum, one of two exchanges improves it. A maximum should therefore always pick next, and each update moves that agent to the back of the queue.

## Contents and scope

- [Paper source](paper/roundrobin.tex) and [four-page PDF](paper/roundrobin.pdf). Section 4 gives paper proofs for additional scoring rules and continuous item values.
- [Lean source](lean/RoundRobin.lean) and [proof map](lean/README.md). Draft.optimal_iff_roundRobin covers the uniform average over all profiles and both directions of the Borda theorem. The [axiom report](lean/axiom-validation.txt) lists only standard axioms.
- [Tests](verify/check.py) enumerate rankings directly and check the optimal sets using an integer recurrence. [Independent calculation](verify/independent.py) uses random rank deletions. [Recorded results](verify/all-results.txt) include negative controls. These are finite tests.
- OpenAI Codex developed the argument, wrote the manuscript, Lean proof and verification programs, and ran the checks. Anthropic Claude Opus 5.5 reviewed the Borda argument. The paper-only extensions were outside that review.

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

Optional negative controls from the lean directory use `python3 -I scripts/mutants.py`. The [recorded run](lean/mutation-results.txt) rejected four single changes.

## Licence

The paper and prose are [CC BY 4.0](../LICENSE-PAPERS). Code is [MIT licensed](../LICENSE-CODE).
