# Checks

Each script asserts the numbers the paper states and ends by printing a line that starts with OK.
`sh check.sh` runs them all (about 15 seconds). Python 3.10 or later; NumPy 2.0 or later (for `np.trapezoid`) for the FFT and the two
floating-point solvers, the standard library otherwise. A failing script stops `check.sh` with its output.

| Script | What it checks | Paper | Time |
|---|---|---|---|
| `search_a.py` | for each eligible m ≤ 10⁴, prime triples p ≤ q ≤ r by trial until one is found (diagonal cases first); failures exactly m = 1, 3 | Prop. 1.1 | 1 s |
| `search_b.py 60000` | written separately: largest prime r downwards, the rest by set lookup; failures exactly m = 1, 3 | Prop. 1.1 | 8 s |
| `distinct_small.py` | up to m = 3000 only 7, 19, 51 lack a representation by three distinct primes | Sec. 2 | 3 s |
| `local_densities.py` | the counts behind (4.1) for p ≤ 47; (4.2) exactly for m = p^e ≤ 1100, p = 3, 7, 11, 17, 19, 23, 29, 31, and to within τ(m)√(mp) for m = 13, 169; for odd m ≤ 150 prime to 5 and m = 441, 637, every primitive point is ±X(a), with fibres ≤ 24 (Lemma 3.1) | Sec. 3, 4 | 1 s |
| `fourier_counts.py` | FFT of the indicator of xyz = 0 mod p, 7 ≤ p ≤ 37: the sizes of the sets x = y = 0 and x = y = z = 0 in Lemma 6.2 (sizes only, not the subspaces), and \|S(h;p)\| ≤ 3.31p at generic h | Lemmas 6.2, 6.3 | 1 s |
| `certify_L_B0.py` | L < 0.00449 and B₀ ≤ 4.7912, in exact rational arithmetic | (5.4), (5.5), App. A | 1 s |
| `certify_B14_23.py` | B(14,2/3) ≤ 4.3095, the margin at w₀ = 4.49 and the exponent bounds 5.993 < 6, 8.995 < 9 | Thm 1.3, App. A | 1 s |
| `float_L_B0.py`, `float_B14_23.py` | the same constants from an independent floating-point solver of the delay equation | App. A | 1 s |

`mutate.py` (the shared runner) and `mutants/verify.toml` plant 16 errors, each a stronger, false claim, a broken
key step, or (four marked "margin") a tighter numerical threshold than the certificate establishes; every one makes its check fail (`mutants/mutation-logs/`). Run `python3 -I mutate.py mutants/verify.toml`
from this folder (Python 3.11 or later, about a minute).
