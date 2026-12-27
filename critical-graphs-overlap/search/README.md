# Searches behind the last section of the paper

These are computations. No proof depends on them, and they are not part of the formal proof.

- `brute.c`: reads connected graphs in graph6 format and tests every edge α-critical one. Compile with `cc -O2 brute.c -o brute` and run
  `geng -c n | ./brute` (geng is part of nauty). `brute-results.txt` covers every connected graph with 2 to 10 vertices; order 10 was split
  into four parts with `geng -c 10 i/4`. No graph fails the conjecture. The two "strong-fail" graphs on ten vertices agree with Krüger's
  two counterexamples to Jansen's stronger question.
- `sat.py`: looks for a counterexample with independence number r on n vertices with a SAT solver (`python3 sat.py r n`, needs python-sat).
  `sat-results.txt` lists the runs. A connected edge α-critical graph with n ≥ 2 vertices has α < n/2 unless it is a single edge, and α ≤ 2 is
  easy, so r = 3, 4, 5 cover n = 11 and 12. The run r = 5, n = 13 was stopped after 170 seconds without an answer. The solver's answers are not certified.
- `counterexamples.g6`: nine counterexamples found by local search, two on 18 vertices and seven on 19. The second is the graph F of the
  paper and the sixth is F⁺.
