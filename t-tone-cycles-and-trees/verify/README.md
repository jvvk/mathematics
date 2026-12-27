No proof depends on these programs. Python 3, standard library only.

- `python3 -I cycles.py`: overlaps (Lemmas 2.1, 2.2) for m = 2..40, every r and every distance up to max(t+1, 3m+3); then colourings of C_n built by Section 2 for t = 2..6 and three residues of n modulo the period, tested from the definition.
- `python3 -I trees.py`: Lemma 3.2 for the triples of one maximum packing on each v = 5..19 points (sampled packings, not all of them); for v <= 11 a tree to depth three, tested from the definition. No tree is tested for v >= 12.
- `cycles_output.txt`, `trees_output.txt`: the expected outputs.
- `mutants.toml`: planted errors, all rejected (`python3 ../lean/scripts/mutate.py mutants.toml`, Python 3.11 or later).
