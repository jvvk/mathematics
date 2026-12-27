# Checks of the finite statements

`python3 -I check_paper.py b091159.txt` runs in a few seconds with the standard library only, and exits with an error if
any check fails.

What it checks:

1. the example of Figure 1, and that its two tiles meet every residue modulo 12 once;
2. the switch identities of Section 5 on 20,000 random instances, with both worked examples;
3. Lemmas 2.1 and 2.2 on all 384 trees with d = 3 and on 400 random trees with d = 4 and 5;
4. for d = 2, 3 and 4: the number of trees, the number of shapes (1, 11, 261), and that every shape has a labelling with
   one label in each slot;
5. Table 1, from the numbers in `b091159.txt` (the b-file of OEIS A091159, taken on trust beyond d = 4);
6. planted errors, each of which must be caught.

What it does not check: the theorems. They are statements about large d, and are proved in the paper and in Lean
(`../lean`).
