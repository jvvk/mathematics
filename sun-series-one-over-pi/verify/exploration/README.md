# Exploration scripts

The first checks of Codex's proof, written before `../recheck.py`. They print what they compute and do not exit
nonzero on a mismatch, so they are a record of the work, not certificates. Nothing in the proof rests on them;
`../certificate.py`, `../modular.gp`, `../recheck.py` and `../recheck_modular.gp` are the checks.

- `v1_pde_curves.py`: the PDEs and that each curve meets Sun's point.
- `v3_AB.py`: identities (A) and (B) on power series.
- `v4_modular.gp`, `v4_modular.out`: the Schwarzian identities and the modular equations.
- `v6_numeric.py`, `v6_numeric.out`: numerical checks at the special points (40-digit working precision; the
  transformation laws at two fixed test points; (C) at z0 only, despite the docstring's mention of other points). **The values of g and
  alpha h + beta g for cases 1 and 2 in `v6_numeric.out` are invalid**: the script sums the double series over a
  box of indices, and that sum does not converge at those two points. The other lines of the file are valid.
- `v6b_cases12.py`, `v6b.out`: cases 1 and 2 again, summed by total degree as in Sun's series. These replace the
  invalid lines above and agree with the right sides to 25 digits.
- `v8_bounds.py`, `v8_roots.out`: the bounds and root ranges of Lemma 5.3 (numerical; the exact root counts are in
  `../modular.gp` and `../recheck_modular.gp`).

Case numbers 1 to 4 are the paper's series (2) to (5).
