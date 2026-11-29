# Lean formalisation

Lean 4 with Mathlib, pinned in `lake-manifest.json`. Build with `lake exe cache get && lake build`, then
`lake env lean CheckClaims.lean` prints the statements and their axioms (also saved in `axiom-validation.txt`).

| Paper | Lean name | Axioms |
|---|---|---|
| Proposition 2, horizontal sides | `Erdos189Par.FourColour.no_mono_horizontal` | standard only |
| Proposition 2, vertical sides | `Erdos189Par.FourColour.no_mono_vertical` | standard only |
| Theorem 3 | `Erdos189Par.ThreeColour.three_colour` | standard only; Kneser's theorem enters as the hypothesis `hK : KneserOpen` |

Statements, in the paper's notation:

- `no_mono_horizontal x y x' y' d (harea : d * (y' - y) = 1 ∨ d * (y' - y) = -1)`: the four points
  `(x, y), (x + d, y), (x', y'), (x' + d, y')` do not all have the same value of `c4 = ⌊2xy⌋ mod 4`.
  `no_mono_vertical` is the same with the coordinates exchanged.
- `three_colour hK c A`: for every `c : ℝ × ℝ → Fin 3` (no measurability) and every `A : Fin 3 → ℝ` there are
  `k` and `x, y, x', y', d` with `d ≠ 0`, `d * (y' - y) = A k`, and the four points above all of colour `k`.

`KneserOpen` (in `RCore.lean`) states Kneser's theorem (Math. Z. 66, 1956) for a compact second-countable abelian
group with no proper open subgroup: `min(1, m(U) + m(V)) ≤ m(U + V)` for nonempty open `U, V` and the Haar probability `m`.

The formal proof of Theorem 3 differs from the paper in one respect. Instead of citing Björklund, Fish and Shkredov
(the paper's Lemma 4), it proves the return-time bound from `KneserOpen`
(`RDynamics.lemmaR`, through the spectral measure of the correlations, `RHerglotz`, `RGroup` and `RCore`), and it
uses conditional measures on the invariant σ-algebra (`RCondition`) in place of the ergodic decomposition.

`scripts/mutants.toml` with `mutate.py`: four false variants of the statements (floors mod 3, area 2, vertical area
condition on horizontal corners, four colours in place of three); every one is rejected.
