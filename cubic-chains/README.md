# Cubic chains and necklaces

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Eight numbered discs in a row, 256, 87, 129, 214, 298, 45, 171, 172, with arcs between neighbours labelled 343 = 7³, 216 = 6³, 512 = 8³."></p>

<p align="center"><b>For n ≥ 2, the numbers 1, …, n can be put in a row with every two neighbours adding up to a cube exactly when n = 305, n = 333 or n ≥ 385; in a circle exactly when n ≥ 473.</b><br><sub>Nob Yoshigahara's question, as stated by Berlekamp and Guy (Crux Math. 46, 2020), and MathOverflow 199677 for cubes.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A *cubic chain* of length n ≥ 2 is an arrangement of 1, …, n in a row in which every two neighbours sum to a cube; it
is a *cubic necklace* if the last and first numbers also sum to a cube. The cubic necklace question was asked on
rec.puzzles in 2002, where Robert Israel proved that a necklace needs n ≥ 473 and found one of length 473. Answering a
question of Nob Yoshigahara, Berlekamp and Guy wrote that cubic chains and necklaces "exist for all sufficiently large
n, but not for n < 295". G. Resta found the least chain (n = 305) and a necklace of length 473, and in 2024 a Mathematica Stack Exchange answer by
azerbajdzan listed exactly which lengths up to 500 have a chain (305, 333, 385 to 500) and a necklace (473 to 500). To
our knowledge nobody had shown that chains and necklaces exist for all large n.

- **Theorem 1.** For n ≥ 2, a cubic chain of length n exists if and only if n ∈ {305, 333} or n ≥ 385.
- **Theorem 2.** For n ≥ 2, a cubic necklace of length n exists if and only if n ≥ 473.

The new result is the classification for every n; for n ≤ 500 it agrees with the 2024 computation.

The lower ends come from vertices with a single possible neighbour (256 has only 87 for 256 ≤ n ≤ 472; 343 and 344
have only 169 and 168 for 344 ≤ n ≤ 384) and from two exhaustive searches for 295 ≤ n ≤ 343. The infinite part is an
induction by dilation, in the pattern of Gerbicz's proof for squares and our earlier proof for triangular and
pentagonal numbers: since 8t³ = (2t)³, the residue classes modulo 8, singly or in pairs, carry smaller instances of
the problem, and a fixed set of numbers below 1920 joins them. Four families of graphs, forty joining patterns and the
base cases up to 15360 make a finite certificate of 68,778 rows, checked by two programs that share no code.

Preprint v1, 31 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25829185](https://doi.org/10.5281/zenodo.25829185). Hexagon: [2612.13165](https://hexagonmath.org/2612.13165). The author used AI tools in this work: OpenAI's Codex
(gpt-6.3-astra) found the induction by dilation, the graph families and the skeletons, and produced the certificate and
its C++ checker; Anthropic's Claude (Opus 5.5) wrote the independent checker, settled lengths 295 to 343 by two
searches, wrote the Lean proofs and drafted the text, as described in the paper's acknowledgement. The author is
responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Edge lifts of the decomposition (8t³ = (2t)³ for all five rows), child bounds c<sub>r</sub>(u) ∈ {⌊u/8⌋, ⌊u/8⌋+1}, T ≤ c<sub>r</sub>(u) < u, balance of every bipartite child, exact cover of [T, u) by residue classes (both directions), and the degree-one facts of Lemma 3 (256 for 256 ≤ n ≤ 472; 343 and 344 for 344 ≤ n ≤ 384) | **formalised in Lean 4 with Mathlib**, standard axioms only, 23/23 planted false statements rejected (see `lean/README.md`) |
| The forty skeletons and all base cases (Proposition 5) | `verify/proof.txt`, checked by `verify/verify.cpp` (Codex) and by `verify/independent/claude_check_cubic.py` (Claude, written from the format description only) |
| The certificate is reproducible | `verify/reproduce.sh` rebuilds it with `search.cpp` and `finite.cpp` and compares byte for byte |
| Lemma 3 (degree facts) | full degree count for every 2 ≤ n ≤ 472 in `verify/independent/claude_check_cubic.py`; Lean for the degree-one facts |
| Proposition 4 (295 ≤ n ≤ 343: chains only at 305 and 333) | `verify/small/dfs_small.py` (plain depth-first search from vertex 256, for 295 ≤ n ≤ 384: 3 chains at 305, 8 at 333, none elsewhere) and `verify/small/cpsat_small.py` (OR-Tools CP-SAT circuit model, for 295 ≤ n ≤ 343); each exits nonzero unless every case is conclusive; DFS checks the exact counts, and CP-SAT checks that chains exist precisely at 305 and 333 |
| The substitution argument itself | proved by hand in the paper; `verify/construct.cpp` expands it and checks its output at 14 sizes up to 1,234,567, and `verify/independent/claude_check_necklaces.py` rechecks the outputs for 122,881 and 1,234,567 |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/`: the certificate `proof.txt` (SHA-256 `99cf80be…51acf77`), Codex's checker, generators and construction
  program, and `CERTIFICATE.md`, Codex's description of the certificate format and of how it was found (its list of
  construction tests is longer than the 14 sizes rerun here).
- `verify/independent/`: Claude's checker and its output, and the necklace recheck.
- `verify/small/`: the two small-case searches and their outputs.
- `lean/`: the formal proofs. See `lean/README.md`.

## Reproduce

A C++17 compiler; Python 3.9 or later with NumPy; OR-Tools for `cpsat_small.py`; Python 3.11 or later for the Lean
mutation runner.

```
cd verify
c++ -O3 -std=c++17 verify.cpp -o verify && ./verify < proof.txt        # ends "ACCEPT 68778 lines"
python3 -I independent/claude_check_cubic.py proof.txt                 # ends "ALL OK"; a few minutes
sh reproduce.sh                                                        # "Regenerated certificate is identical."
c++ -O3 -std=c++17 construct.cpp -o construct
./construct --check 385 472 473 949 950 15359 15360 15361 15367 122879 122880 122881 1000000 1234567
./construct 122881 > neck_122881.txt && ./construct 1234567 > neck_1234567.txt
python3 -I independent/claude_check_necklaces.py neck_122881.txt 122881 neck_1234567.txt 1234567
cd small
python3 -I cpsat_small.py --fresh                                      # 295..343 into small_results.fresh.jsonl; minutes
python3 -I dfs_small.py                                                # 295..384; about 50 minutes
```

For the Lean proofs see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
