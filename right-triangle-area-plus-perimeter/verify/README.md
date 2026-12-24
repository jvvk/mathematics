# Verification

Run `sh check.sh` from this folder (about 30 seconds; the census holds every triangle in memory, about 4 GB). It
compiles and runs the census, then the two independent checks, and ends with `ALL CHECKS PASSED`.

| Program | What it checks | Method |
|---|---|---|
| `census.c` + `check_census.py` | Table 1 at 10⁵, 10⁷, …, 10¹⁵; 260,500,604 triangles with value ≤ 10¹⁵; no value with R(A) ≥ 4 | for each inradius r, the factorisations 2r² = xy with x ≤ y give legs x + 2r, y + 2r and value (r + 2)(3r + x + y); values sorted and counted |
| `recheck.py` | Table 1 at 10⁵, 10⁷, 10⁹; the four values of the Greek manuscript have one triangle each; 900 is the least shared value and 16380 the least value with three triangles | Euclid parameters (m, n, k), standard library only; shares no code with `census.c` |
| `family.py` | Proposition 1 (symbolic identity); A_k < 7776(k+1)¹⁰ and A_k increasing; A_1 = 9120; R(A_k) = 2 exactly for k = 1, …, 5 | sympy for the identities; R(A) from the divisor criterion of Section 2 |

Planted errors: `python3 -I mutate.py mutants/<name>.toml` for `census` (4), `census_c` (2), `recheck` (4) and `family` (5).
`census_c` plants errors in the enumeration program itself (a smaller inradius bound, missing divisors); the others
state a stronger, false claim (a table entry off by one, a value with four triangles, a wrong least shared
value, three triangles for a family member, a wrong constant in the bound); each must make its check fail with an
`AssertionError`, and the unmutated file must pass. All 15 are rejected; logs in `mutants/logs/`.
