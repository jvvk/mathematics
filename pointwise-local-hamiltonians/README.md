# A Hamiltonian that acts locally on every state of a qubit subspace acts locally on the whole subspace

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="700" alt="A row of six qubits, each with its own single-qubit term above it: one sum of single-qubit terms serves every state of the subspace."></p>

<p align="center"><b>If a Hermitian H moves every state of an invariant qubit subspace the way some sum of single-qubit Hamiltonians would,<br>then one such sum works for the whole subspace at once.</b><br><sub>Answers <a href="https://physics.stackexchange.com/q/797030">Physics Stack Exchange 797030</a></sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let S be the real span of the operators that act as a Hermitian 2 × 2 matrix on one qubit and as the identity elsewhere.

**Theorem.** Let W be a complex subspace of L qubits and H a Hermitian operator with HW ⊆ W. If for every w ∈ W there is K_w ∈ S, which may depend on w, with Hw = K_w w, then there is a single K ∈ S with Hw = Kw for every w ∈ W.

The question was asked on Physics Stack Exchange in January 2024 and had no answer.

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25732674](https://doi.org/10.5281/zenodo.25732674). Hexagon: [2612.10664](https://hexagonmath.org/2612.10664). Prepared with AI assistance: OpenAI's Codex found the proof; Codex and Anthropic's Claude Fable checked it in separate AI review sessions, which are not external refereeing; Anthropic's Claude (Opus) checked its central sections and drafted the text (details in the paper). The author is responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| The theorem | proved in the paper; **not formally verified**. Checked step by step in two independent AI review sessions (Codex and Claude Fable), neither finding a wrong step; Sections 2 to 4 also read line by line by Claude Opus |
| The statement on examples | `verify/check.py` runs 399 test cases on 1 to 5 qubits (with repeated subspaces; 302 with more than scalar solutions). For each it compares the Hermitian operators passing the pointwise test at the basis vectors and at random vectors of W with {V\*KV : K ∈ S, KW ⊆ W}, where the columns of V form an orthonormal basis of W: no mismatch. It also confirms that random samples alone give a false mismatch for one qubit with the Y term removed from S, so the comparison can fail |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/`: `check.py` and its output `check-output.txt`.

## Reproduce

Requirements: Python 3.10 or later with numpy, and a LaTeX installation.

```
set -e -o pipefail
cd verify
python3 check.py | diff - check-output.txt      # a few seconds
cd ../paper
latexmk -pdf note.tex
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
