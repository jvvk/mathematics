# A Ramsey number for two-graphs: 25 ≤ f(5) ≤ 29

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The 23 points of the field with 23 elements on a circle, the point at infinity in the middle, and the four base triples {0, 1, r} for r = 2, 3, 5, 13 drawn as triangles."></p>

<p align="center"><b>Every triple system on 29 points has five points whose triples form a two-graph, by a counting argument on even four-sets;<br>a 24-point system on 𝔽₂₃ ∪ {∞} has no such five points. So 25 ≤ f(5) ≤ 29.</b><br><sub>Partial progress on <a href="https://mathoverflow.net/q/300018">MathOverflow 300018</a> · upper bound by hand · lower bound checked by two independent programs</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

In a triple system, call a set of points *nice* if every four of them contain an even number of triples, so that the triples inside it form a two-graph. Let $`f(n)`$ be the least $`m`$ such that every triple system on $`m`$ points has a nice $`n`$-set. The question was asked on [MathOverflow 300018](https://mathoverflow.net/q/300018) (bof, 2018) and on [Mathematics Stack Exchange 2742781](https://math.stackexchange.com/q/2742781), where no values were given. The only upper bounds came from hypergraph Ramsey numbers such as $`R(5,5;3)`$, whose values are unknown.

**Theorem.** $`f(4) = 5`$ and $`25 \le f(5) \le 29`$.

- $`f(4) = 5`$: the five four-subsets of any five-set hold every triple twice between them, so an odd number of them, at least one, is even.
- $`f(5) \le 29`$: in a system with no nice five-set every five-set has one or three even four-sets. Counting pairs of even four-sets that share three points gives $`\sum_T P_n(d_T) = 0`$, where $`d_T`$ counts the even four-sets containing $`T`$ and $`P_n`$ is an explicit quadratic. At $`n = 29`$, $`P_{29}(d) = (d-10)(d-39/4)`$ forces every $`d_T = 10`$, and a parity count over the 25 five-sets containing a four-set then makes every four-set even, a contradiction.
- $`f(5) \ge 25`$: on $`\mathbb F_{23} \cup \{\infty\}`$ take the triples $`\{b, b+a, b+ra\}`$ with $`a`$ a nonzero square mod 23 and $`r \in \{2, 3, 5, 13\}`$: 1,012 triples, and no nice five-set among the 42,504.

Preprint v1, 29 December 2026, not peer reviewed. Partial progress: 25 to 28 points remain undecided. The upper bound uses no computation; the lower bound is an exhaustive check, done by two programs written separately. The author used AI tools in this work: OpenAI's Codex (GPT-6.3-Astra) found both bounds, the counting identity and the 24-point system; Anthropic's Claude (Opus 5.5) checked them by hand and with an independent program and drafted the text. The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf` (4 pages), and `make_visual.py`, which draws `visual.svg`.
- `verify/`:
  - `witness24.json`: the 1,012 triples on points 0 to 23 (23 is $`\infty`$).
  - `check24.py`: the finder's check. It rebuilds the system from the formula, compares it with the file, and counts even four-sets on every five-set (log `check24.log`).
  - `claude_check_f5.py`: an independent check sharing no code with `check24.py`. It builds the system from its own description and checks every five-set; checks $`f(4) = 5`$ over all 1,024 systems on five points; checks the pair-count identity on random systems of 7, 8 and 9 points; and checks $`P_{29}`$ and $`P_{28}`$ (log `claude_check_f5.log`). With `--mutant drop13` or `--mutant r7` it builds a broken system and must fail (`mutants.log`).

## Reproduce

```
cd verify && python3 check24.py && python3 claude_check_f5.py witness24.json   # about 20 seconds
python3 claude_check_f5.py --mutant drop13; python3 claude_check_f5.py --mutant r7   # each must print FAIL
cd ../paper && latexmk -pdf note.tex
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
