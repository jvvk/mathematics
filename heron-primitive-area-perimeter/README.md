# Primitive Heron triangles with a common perimeter and area

<!-- visual:start -->
<p align="center"><b>Infinitely many perimeter–area pairs are shared by five primitive Heron triangles, and each of the counts 1, 2 and 3 occurs exactly, infinitely often.</b><br><sub>Bremner (2006) knew no four · five rows of quadratic forms on one elliptic quartic · Green–Tao–Ziegler moves six primes without creating triangles · on any ray A = rP²/4 the count is eventually at most 2^(ρ−1)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The triangles (24, 37, 37), (29, 29, 40) and (25, 34, 39) have coprime sides, perimeter 98 and area 420. Without the coprimality condition arbitrarily many integer triangles can share a perimeter and an area (van Luijk, J. Number Theory 123 (2007)), but scaling does not help a primitive set, since dividing by the common factor changes the perimeter. Bremner (Ann. Math. Inform. 33 (2006), last paragraph) asked how many primitive Heron triangles can share a perimeter and an area, and knew no four. Computer searches have since found sets of up to eight (OEIS A385976; the emath forum, thread 17031), but no infinite family of four or more had been proved. Write H\*(P, A) for the number of primitive triangles with perimeter P and area A.

- **Theorem 1.** H\*(P, A) ≥ 5 for infinitely many pairs (P, A), with P unbounded.
- **Theorem 2.** For each k ∈ {1, 2, 3}, H\*(P, A) = k for infinitely many pairs (P, A), with P unbounded.
- **Theorem 3.** Fix a rational r with 0 < r² < 1/27 and let ρ be the rank of E_c: Y² = X³ + X² − 72cX − 64c − 432c², c = r². For all large P, H\*(P, rP²/4) ≤ 2^(ρ−1) (and 0 if ρ = 0). So H\* is bounded on every ray, and unbounded counts, if they exist, need curves of growing rank.

A triangle with semiperimeter s and area A is a triple x = s − a, y = s − b, z = s − c with sum s and product A²/s, and it is primitive exactly when no odd prime divides all of x, y, z and they are not all of one parity. For m > n coprime, n odd, 3 ∤ m − n, one identity gives three primitive triples at s = (m² + mn + n²)² (two of them isosceles, the pair classified on emath in July 2025). Theorem 1 uses five triples whose entries are quadratic forms in six linear factors a, …, d, m, n, with sum 703703mn; the common area is rational exactly when 7215abcd is a square, a single elliptic quartic. A rational point on it of infinite order, at which all five triangles have side gcd 1155, is approximated by its multiples at the real place and at finitely many primes, which keeps the five triangles positive, distinct and primitive after one division. Theorem 2 starts from a finite example with exactly 3, 2 or 1 primitive triangles and moves six of its prime factors to new primes congruent to the old ones modulo a large M (Green, Tao and Ziegler's theorem on primes in linear forms); every row for the new pair maps back to a row for the old one, so the count cannot grow. Theorem 3 maps a triangle on the ray to a point of E_c on the bounded component; primitivity forces the points with a given s into a subgroup of deep formal-group level, and a canonical-height estimate puts distinct triangles in distinct classes modulo twice that subgroup. Whether H\* is unbounded remains open.

Preprint v1, 25 December 2026; not peer reviewed. Prepared with AI assistance: the proofs were found by Codex (OpenAI) and checked, re-derived, formalised and written up by Claude (Anthropic); see the declaration in the paper.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Proposition 1 (three primitive rows) | identities in `certificate.py` (by evaluation) and `recheck.py` (symbolic) and in Lean; the proposition itself on every admissible (m, n) with m < 60 |
| Remark 1 (a fourth row on a rank-one quartic) | the degree-eight identity in both programs and Lean; rank 1 and the point (4/3, 25/9) in `remark1_rank.gp`; the fourth row at (4, 3) |
| Lemma 2 and the seed of Section 4 | the five sums and products, SN = (3379530mn)²·7215abcd, the seed's square condition, the gcd table, five distinct primitive triangles and their integral area: both programs and Lean (31 theorems in all) |
| Lemma 3 (the seed has infinite order) | reduction data modulo 31 and 71 in both programs and Lean; canonical height 48.66 in `order.gp` |
| Section 5 (exact counts 3, 2, 1) | full row enumeration by divisors (`certificate.py`) and by a scan over all smallest coordinates (`recheck.py`); M = 30·2⁷⁰ > 3N₀ in both and in Lean |
| Section 6 (the model E_c) | the point map and the discriminant 256c(1 − 27c)³, by random rationals (`certificate.py`), symbolically (`recheck.py`) and in Lean |
| Theorems 1 to 3 beyond these facts | proved in the paper from Green–Tao–Ziegler, Mordell–Weil and canonical heights; not formalised |
| Planted errors | 21 mutants in the Python checkers and 12 Lean mutants, all rejected |

## Contents

- `paper/`: `heron-primitive.tex` and `.pdf`.
- `verify/`: `README.md` there lists each command, what it checks and how long it takes.
  - `certificate.py`: every finite claim, Python standard library.
  - `recheck.py`: an independent recheck in sympy; shares no code with the certificate.
  - `order.gp`, `audit.gp`, `remark1_rank.gp`: PARI/GP checks of the curves.
  - `check.sh`: runs all of them.
  - `mutate.py`, `mutants/`: the planted-error suites and their last run.
- `lean/`: Lean 4 formalisation of the identities and finite facts (its own Lake project; `lean/README.md` maps each statement to its Lean name).

## Reproduce

```
cd paper && latexmk -pdf heron-primitive.tex
cd ../verify
sh check.sh                                       # prints ALL CHECKERS PASSED (Python 3.9+, sympy, PARI/GP 2.15+)
python3 -I mutate.py mutants/certificate.toml && python3 -I mutate.py mutants/recheck.toml   # optional, Python 3.11+
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean   # Lean: statements and their axioms
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
