# Mathematics

Papers and notes by Vamshi Jandhyala, each with the code that checks it. Every folder is self-contained: `paper/` holds the source and PDF, `verify/` the checks, and `lean/` a Lean 4 formalisation where there is one, as its own Lake project pinned to the Mathlib version it was checked with.

<!-- visual:start -->
### Open problems settled, formally verified

Each result is checked end to end in Lean 4.

<table>
<tr>
<td width="50%" valign="top">
<a href="delicate-words"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/delicate-words.svg" width="100%" alt="Words that stay delicate under many changes"></a>
<p><b><a href="delicate-words">Words that stay delicate under many changes</a></b><br>
Some long words never repeat themselves: with three letters one can avoid every square, a block written twice in a row. Call such a word delicate if every small change to it creates a repetition. In 2022 Przybocki asked whether words can be this fragile for changes of up to k letters, for every k, in three families. For words of two letters without overlaps they can: the nearest other word to a Thue–Morse block of length 2^r differs in exactly a quarter of the letters. Without cubes or without squares they cannot. Every such word has another one close by, with changes inside 480 consecutive letters for cubes and in at most 1082 letters for squares.<br>
<sub><a href="delicate-words/paper">paper</a> · <a href="delicate-words/lean">Lean</a> · <a href="delicate-words/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="feldman-bandit-myopic"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/feldman-bandit-myopic.svg" width="100%" alt="Myopic play is optimal in Feldman's bandit with any number of arms"></a>
<p><b><a href="feldman-bandit-myopic">Myopic play is optimal in Feldman's bandit with any number of arms</a></b><br>
One slot machine among several wins with a different probability from all the others, and you do not know which it is. Is it best always to play a machine that is most likely to win right now? For the expected number of wins this has long been known. Nouiehed and Ross conjectured in 2018 that it also gives the best chance of at least k wins in n plays, for every k and n, and in 2022 Chen, Lin and Zhang proved it for two machines. It holds for any number of machines. The key is that the loss from playing a machine first does not depend on the machines ranked below it.<br>
<sub><a href="feldman-bandit-myopic/paper">paper</a> · <a href="feldman-bandit-myopic/lean">Lean</a> · <a href="feldman-bandit-myopic/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="star-critical-groups"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/star-critical-groups.svg" width="100%" alt="The largest cyclic critical group on a star or a complete graph"></a>
<p><b><a href="star-critical-groups">The largest cyclic critical group on a star or a complete graph</a></b><br>
Put positive integers d and r on every vertex of a graph so that d times r is the sum of the values r at the neighbours. Such a labelling has a finite abelian group attached to it, its critical group. On a star with n leaves the labellings are the ways to write a whole number as a sum of n unit fractions. Archer, Diaz-Lopez, Glass and Louwsma found one whose group is cyclic of order 1, 2, 6, 42, 1806, … (each term is the last one squared plus itself), and conjectured in 2024 that no cyclic group is larger once n ≥ 4. This is true, for stars and for complete graphs.<br>
<sub><a href="star-critical-groups/paper">paper</a> · <a href="star-critical-groups/lean">Lean</a> · <a href="star-critical-groups/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="triangle-free-eternal-domination"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/triangle-free-eternal-domination.svg" width="100%" alt="Triangle-free graphs that need few guards but many cliques"></a>
<p><b><a href="triangle-free-eternal-domination">Triangle-free graphs that need few guards but many cliques</a></b><br>
Guards stand on some vertices of a graph. An attacker keeps naming unguarded vertices, and each time a neighbouring guard must move there. The least number of guards that can answer for ever is at least the size of the largest independent set, and at most the number of cliques needed to cover the graph. Klostermeyer and Mynhardt asked in 2015 whether a graph without triangles can meet the first bound but not the second. It can: every Hadamard matrix of order t ≥ 28 gives such a graph on 4t − 1 vertices. A computer finds one on 27 vertices. The least possible number of vertices, between 15 and 27, stays open.<br>
<sub><a href="triangle-free-eternal-domination/paper">paper</a> · <a href="triangle-free-eternal-domination/lean">Lean</a> · <a href="triangle-free-eternal-domination/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="weak-odd-coverings"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/weak-odd-coverings.svg" width="100%" alt="Every digraph has a weak-odd covering with two colours"></a>
<p><b><a href="weak-odd-coverings">Every digraph has a weak-odd covering with two colours</a></b><br>
Colour the arcs of a digraph so that every vertex has a colour that occurs an odd number of times among the arcs coming in, if there are any, and an odd number of times among the arcs going out, if there are any. Three colours always suffice, and two do not. In 2022 Hernández-Cruz, Petruševski and Škrekovski asked whether two are enough when an arc may carry both. They are, for every finite digraph, with loops and parallel arcs allowed; before, this was known for tournaments. The proof labels a spanning tree from the leaves to the root and repairs the root by one exchange. How few arcs need both colours stays open.<br>
<sub><a href="weak-odd-coverings/paper">paper</a> · <a href="weak-odd-coverings/lean">Lean</a> · <a href="weak-odd-coverings/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="critical-graphs-overlap"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/critical-graphs-overlap.svg" width="100%" alt="Critical graphs in which all maximum independent sets overlap"></a>
<p><b><a href="critical-graphs-overlap">Critical graphs in which all maximum independent sets overlap</a></b><br>
Call a graph critical if removing any edge makes room for a larger independent set. After a question of Krüger (2015), Deniz, Levit and Mandrescu conjectured in 2023 that such a graph, if it has no isolated vertices, always has two maximum independent sets with no vertex in common. It is false: there is a connected counterexample on n vertices for every n ≥ 18. Glued copies of the one with 18 vertices give graphs in which any two maximum independent sets share at least k vertices, for every k. Whether a counterexample with 13 to 17 vertices exists stays open.<br>
<sub><a href="critical-graphs-overlap/paper">paper</a> · <a href="critical-graphs-overlap/lean">Lean</a> · <a href="critical-graphs-overlap/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="t-tone-cycles-and-trees"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/t-tone-cycles-and-trees.svg" width="100%" alt="t-tone colourings of long cycles, and 3-tone colourings of trees"></a>
<p><b><a href="t-tone-cycles-and-trees">t-tone colourings of long cycles, and 3-tone colourings of trees</a></b><br>
Give every vertex of a graph t colours so that two vertices at distance d share fewer than d of them. Cranston and LaFayette conjectured in 2023 that a long cycle needs no more colours than a long path, and proved it for t = 3, 4 and 5. It holds for every t ≥ 2. For t = 3, every tree needs exactly as many colours as the star of the same maximum degree Δ ≥ 2, the first open case of a conjecture of Bennett and Nichols (2025), who checked Δ ≤ 7; t ≥ 4 stays open. Both proofs repair a good local pattern by exchanging pairs of colours.<br>
<sub><a href="t-tone-cycles-and-trees/paper">paper</a> · <a href="t-tone-cycles-and-trees/lean">Lean</a> · <a href="t-tone-cycles-and-trees/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="maker-breaker-prime-squares"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/maker-breaker-prime-squares.svg" width="100%" alt="A Maker-Breaker game with unit fractions: Maker can win on {1, …, p²}"></a>
<p><b><a href="maker-breaker-prime-squares">A Maker-Breaker game with unit fractions: Maker can win on {1, …, p²}</a></b><br>
Two players take turns to claim numbers from 1 to n. Maker, who moves first, wins on owning numbers whose reciprocals, k of them with repeats allowed, add up to another unit fraction in Maker's hands. Gaiser and Horn conjectured in 2024 that n = k + 2 is the least board on which Maker can win when k + 1 is the square of an odd prime. Maker already wins on k + 1 = 43² = 1849 numbers, and for infinitely many other primes: the fourth move completes one of two threats made by the third. Which other primes allow this stays open.<br>
<sub><a href="maker-breaker-prime-squares/paper">paper</a> · <a href="maker-breaker-prime-squares/lean">Lean</a> · <a href="maker-breaker-prime-squares/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="albus-two-heaps"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/albus-two-heaps.svg" width="100%" alt="The P-positions of two-heap ALBUS"></a>
<p><b><a href="albus-two-heaps">The P-positions of two-heap ALBUS</a></b><br>
ALBUS is Nim in which a player may not remove as many counters as any current heap holds. Nowakowski's list of unsolved problems in combinatorial games (Games of No Chance 6, 2025, A19) records two heaps as unsolved; a solution claimed at Games-at-Dal 2014 was never written down. Write s(k) for the total exponent of 2, 3 and 5 in k. The P-positions are {k, k} and {k, 2k} with s(k) even, and {2k, 3k} and {3k, 5k} with k odd and the exponents of 3 and 5 in k both even. Every heap size is the larger heap of exactly one P-position.<br>
<sub><a href="albus-two-heaps/paper">paper</a> · <a href="albus-two-heaps/lean">Lean</a> · <a href="albus-two-heaps/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="sequential-spectrum"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/sequential-spectrum.svg" width="100%" alt="Every finite set is the sequential spectrum of a connected graph"></a>
<p><b><a href="sequential-spectrum">Every finite set is the sequential spectrum of a connected graph</a></b><br>
Place the numbers k, k+1, …, k+n−1 on the n vertices and edges of a graph, one on each, so that every edge carries the difference of the numbers at its ends. A graph may allow this for some k and not for others: a path with three vertices allows only k = 1 and k = 2. Slater conjectured that every finite set of positive integers is the set of allowed k for some graph (Graph Theory: Favorite Conjectures and Open Problems 1, 2016). It is, and the graph can be connected. In a sparse random bipartite graph every such numbering is affine apart from a few vertices, and pendant edges let one vertex move by exactly the amounts that S asks for. The proof shows that such a graph exists and does not name one. Lean checks the statement above; the paper's bound on the size of the graph is proved on paper only.<br>
<sub><a href="sequential-spectrum/paper">paper</a> · <a href="sequential-spectrum/lean">Lean</a> · <a href="sequential-spectrum/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="corner-biased-exponents"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/corner-biased.svg" width="100%" alt="Universal exponents for corner percolation with biased line labels"></a>
<p><b><a href="corner-biased-exponents">Universal exponents for corner percolation with biased line labels</a></b><br>
Keep every other edge on each line of the square grid, choosing the phase of each vertical line with probability p and of each horizontal line with probability q; every vertex has degree two, so the picture is a union of loops. Pete found the exponents (5 − √17)/4 and (1 + √17)/4 for fair choices and asked whether bias could change them. It cannot: for all fixed 0 < p, q < 1, almost surely every component is finite, and the diameter tail and the mean loop length keep Pete's exponents. For a common bias other than 1/2, a since-removed preprint of Zixuan He reported the key nonvanishing first; unequal biases and the exponents at exact diameter are new here. Vanishing of the leading mode would force a rectifiable path inside a level set of additive Brownian motion.<br>
<sub><a href="corner-biased-exponents/paper">paper</a> · <a href="corner-biased-exponents/lean">Lean</a> · <a href="corner-biased-exponents/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="ordered-partitions-sperner"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/ordered-sperner.svg" width="100%" alt="The Sperner property of ordered set partitions"></a>
<p><b><a href="ordered-partitions-sperner">The Sperner property of ordered set partitions</a></b><br>
Order the ordered partitions of {1, …, n} by merging two neighbouring blocks; the level with b blocks has b! S(n, b) elements. Giovanni Rossi asked on MathOverflow whether this poset, the face poset of the permutohedron, is Sperner. It is: every pair of adjacent levels has a matching saturating the smaller one, so no antichain beats the largest level. The proof uses a matching on one range of pairs of levels and a coupling of the two uniform laws on covers on the other.<br>
<sub><a href="ordered-partitions-sperner/paper">paper</a> · <a href="ordered-partitions-sperner/lean">Lean</a> · <a href="ordered-partitions-sperner/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="stanley-averaging-moves"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/averaging.svg" width="100%" alt="Stanley's averaging procedure: the least and the most moves"></a>
<p><b><a href="stanley-averaging-moves">Stanley's averaging procedure: the least and the most moves</a></b><br>
Replace two numbers of the same parity by two copies of their average until no move is left. Stanley asked for the least and the most numbers of moves from {1, …, n}. The most is (n³−n)/24 for odd n and (n³−4n)/24 for even n: the variance drops by at least 2 per move, and the bound is reached because averaging x−1 and x+1 is a chip-firing move run backwards, so the longest run is a pile of chips spreading out, read in reverse. The least is (n−1)/2 for odd n and 2⌊n/4⌋ for even n, from counting distinct values and a parity argument when 4 divides n.<br>
<sub><a href="stanley-averaging-moves/paper">paper</a> · <a href="stanley-averaging-moves/lean">Lean</a> · <a href="stanley-averaging-moves/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="alignment-games-k"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/alignment.svg" width="100%" alt="Alignment games with two fixed-size choices"></a>
<p><b><a href="alignment-games-k">Alignment games with two fixed-size choices</a></b><br>
A Hider and a Searcher each pick k of n weighted locations, and the Searcher pays the weight of the locations picked by exactly one of them. Gerum and Lidbetter solved k = 1 and left larger k open. Solved for every k: two levels s ≤ t decide everything. Above t both players use level probabilities, between s and t nobody goes, and below s the Searcher always searches. The levels are the saddle point of an explicit convex-concave function.<br>
<sub><a href="alignment-games-k/paper">paper</a> · <a href="alignment-games-k/lean">Lean</a> · <a href="alignment-games-k/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="pure-search-two-boxes"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/pure-search.svg" width="100%" alt="The best way to search two boxes"></a>
<p><b><a href="pure-search-two-boxes">The best way to search two boxes</a></b><br>
An object is hidden in one of two boxes; each look into the right box finds it with probability (m−1)/m, and the searcher must fix the order of looks in advance. Bui, Lidbetter and Lin conjectured from computations for m = 3 that the best order is 1, 2, then m−1 looks at box 2 and m−1 at box 1, repeated forever. True for every m ≥ 3, and it is the only best order up to swapping the boxes: after the first two looks each box has a fixed budget, and every departure from the pattern costs one box more than the slack in its budget.<br>
<sub><a href="pure-search-two-boxes/paper">paper</a> · <a href="pure-search-two-boxes/lean">Lean</a> · <a href="pure-search-two-boxes/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="four-colours-prescribed-side"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/four-colours.svg" width="100%" alt="Exactly four colours for unit-area parallelograms with a prescribed side"></a>
<p><b><a href="four-colours-prescribed-side">Exactly four colours for unit-area parallelograms with a prescribed side</a></b><br>
Erdős and Graham asked whether every finite colouring of the plane has a colour class with parallelograms of every area. Kovač showed that if the parallelogram must have a side parallel to one of finitely many given lines, a finite colouring avoids area 1; for the two axes he used five colours. The exact number for one or two directions is 4: the colouring ⌊2xy⌋ mod 4 works, and in every 3-colouring some class has parallelograms of every area with a side in the prescribed direction, by an invariant measure and a return-time form of Kneser's theorem.<br>
<sub><a href="four-colours-prescribed-side/paper">paper</a> · <a href="four-colours-prescribed-side/lean">Lean</a> · <a href="four-colours-prescribed-side/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="quiz-show-ratio"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/quiz-show.svg" width="100%" alt="The quiz show bound only gets better"></a>
<p><b><a href="quiz-show-ratio">The quiz show bound only gets better</a></b><br>
A quiz show host splits a main pot and a consolation pot among the questions; the contestant picks the order and stops at her first wrong answer. Yao, Lidbetter and Baykal-Gürsoy gave an explicit bound vₖ on the value v and conjectured from numerical examples that v / vₖ never decreases as the main pot grows. True for every number of questions: the contestant's problem is planar, v and vₖ are support functions of two nested polygons, and the best point of the smaller one never lies steeper than the best corner of the larger.<br>
<sub><a href="quiz-show-ratio/paper">paper</a> · <a href="quiz-show-ratio/lean">Lean</a> · <a href="quiz-show-ratio/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="stick-breaking-uniqueness"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/stick-breaking.svg" width="100%" alt="Breaking a stick evenly: the greedy assumption is not needed"></a>
<p><b><a href="stick-breaking-uniqueness">Breaking a stick evenly: the greedy assumption is not needed</a></b><br>
Break a stick again and again, keeping the pieces as even as possible at every step. De Bruijn and Erdős found the sharp constants and the sequence log₂(2n − 1) mod 1 that meets them strictly; Brethouwer, Buijsrogge and Fokkink proved it unique among eventually greedy sequences and asked whether that assumption can go. It can: the bounds pin the sticks present after N points to the N-th to (2N−1)-th to be broken, which forces the greedy tree from the first break.<br>
<sub><a href="stick-breaking-uniqueness/paper">paper</a> · <a href="stick-breaking-uniqueness/lean">Lean</a> · <a href="stick-breaking-uniqueness/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="backjumping-counterexample"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/backjumping.svg" width="100%" alt="Searching the easy place last: backjumping in search and rescue games"></a>
<p><b><a href="backjumping-counterexample">Searching the easy place last: backjumping in search and rescue games</a></b><br>
A Searcher visits locations one at a time, every visit must succeed, and a Hider picks the target. Brethouwer and Fokkink conjectured that with negatively correlated visits some optimal search backjumps, always moving to an unvisited part of the tree. False: on five locations no optimal search ever backjumps, because the easy location is best visited late and backjumping forces it into the first two visits.<br>
<sub><a href="backjumping-counterexample/paper">paper</a> · <a href="backjumping-counterexample/lean">Lean</a> · <a href="backjumping-counterexample/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="triangular-pentagonal-chains"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/trichains.svg" width="100%" alt="Triangular chains, for every n"></a>
<p><b><a href="triangular-pentagonal-chains">Triangular chains, for every n</a></b><br>
1, 2, …, n can be lined up so that neighbours sum to triangular numbers for n = 2 and every n ≥ 9, and closed into a loop for n ≥ 12 except 14; the pentagonal analogue too. Berlekamp and Guy asked for proofs.<br>
<sub><a href="triangular-pentagonal-chains/paper">paper</a> · <a href="triangular-pentagonal-chains/lean">Lean</a> · <a href="triangular-pentagonal-chains/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="almost-square-tilings"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/almost-squares.svg" width="100%" alt="Almost-squares in almost-squares"></a>
<p><b><a href="almost-square-tilings">Almost-squares in almost-squares</a></b><br>
Which k × (k+1) rectangles split into smaller distinct ones: exactly 4, 10, 12, 14, 15, 18 and every k ≥ 20. Friedman's conjecture.<br>
<sub><a href="almost-square-tilings/paper">paper</a> · <a href="almost-square-tilings/lean">Lean</a> · <a href="almost-square-tilings/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="two-triangulations-hull"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/triangulations.svg" width="100%" alt="Two triangulations, one outline"></a>
<p><b><a href="two-triangulations-hull">Two triangulations, one outline</a></b><br>
From nine points on, two triangulations can share nothing but the five outline edges, answering Rote.<br>
<sub><a href="two-triangulations-hull/paper">paper</a> · <a href="two-triangulations-hull/lean">Lean</a> · <a href="two-triangulations-hull/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="smallest-enclosing-copy"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/enclosing.svg" width="100%" alt="Does the smallest copy fit?"></a>
<p><b><a href="smallest-enclosing-copy">Does the smallest copy fit?</a></b><br>
For many random points in an equilateral triangle, the smallest enclosing copy fits inside with probability tending to 13/48, not 1/2.<br>
<sub><a href="smallest-enclosing-copy/paper">paper</a> · <a href="smallest-enclosing-copy/lean">Lean</a> · <a href="smallest-enclosing-copy/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="random-chords-two-circles"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/chords.svg" width="100%" alt="Random lines past three circles"></a>
<p><b><a href="random-chords-two-circles">Random lines past three circles</a></b><br>
Lines AB and BC hit the third circle equally often, for every ratio of radii in geometric progression.<br>
<sub><a href="random-chords-two-circles/paper">paper</a> · <a href="random-chords-two-circles/lean">Lean</a> · <a href="random-chords-two-circles/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="hamiltonian-cubic-graph"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/cubic.svg" width="100%" alt="A cubic graph with no (n−1)-cycle"></a>
<p><b><a href="hamiltonian-cubic-graph">A cubic graph with no (n−1)-cycle</a></b><br>
Hamiltonian, not bipartite, and no cycle of length 19: an answer to Gordon Royle's question.<br>
<sub><a href="hamiltonian-cubic-graph/paper">paper</a> · <a href="hamiltonian-cubic-graph/lean">Lean</a> · <a href="hamiltonian-cubic-graph/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="shuffle-anti-squares"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/necklace.svg" width="100%" alt="Necklaces no cut can split"></a>
<p><b><a href="shuffle-anti-squares">Necklaces no cut can split</a></b><br>
Shuffle anti-squares exist in every even length from 24, as Grytczuk, Pawlik and Pleszczyński conjectured.<br>
<sub><a href="shuffle-anti-squares/paper">paper</a> · <a href="shuffle-anti-squares/lean">Lean</a> · <a href="shuffle-anti-squares/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="mex-sequence-not-periodic"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/mex.svg" width="100%" alt="A mex sequence that never repeats"></a>
<p><b><a href="mex-sequence-not-periodic">A mex sequence that never repeats</a></b><br>
Guy's question E27: the sequence from 1,1,1,0,1,0,1,1 is unbounded, so not ultimately periodic.<br>
<sub><a href="mex-sequence-not-periodic/paper">paper</a> · <a href="mex-sequence-not-periodic/lean">Lean</a> · <a href="mex-sequence-not-periodic/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="hofstadter-conway-comparison"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/conway.svg" width="100%" alt="Newman-Conway and its cousin"></a>
<p><b><a href="hofstadter-conway-comparison">Newman-Conway and its cousin</a></b><br>
Alkan's alternating variant never strays further from n/2 than the Newman-Conway sequence.<br>
<sub><a href="hofstadter-conway-comparison/paper">paper</a> · <a href="hofstadter-conway-comparison/lean">Lean</a> · <a href="hofstadter-conway-comparison/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="polynomial-lemniscates"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/lemniscates.svg" width="100%" alt="Two figures of eight"></a>
<p><b><a href="polynomial-lemniscates">Two figures of eight</a></b><br>
Polynomial lemniscates meet in at most 2n₁n₂ − 2 points; two lemniscates of Bernoulli in at most six.<br>
<sub><a href="polynomial-lemniscates/paper">paper</a> · <a href="polynomial-lemniscates/lean">Lean</a> · <a href="polynomial-lemniscates/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="balanced-ternary-quotients"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/balanced-ternary.svg" width="100%" alt="Quotients of balanced ternary numbers"></a>
<p><b><a href="balanced-ternary-quotients">Quotients of balanced ternary numbers</a></b><br>
Guy's question F31: infinitely many integers are not a ratio of two numbers whose balanced-ternary digits are all 1 or −1.<br>
<sub><a href="balanced-ternary-quotients/paper">paper</a> · <a href="balanced-ternary-quotients/lean">Lean</a> · <a href="balanced-ternary-quotients/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="descent-sets-inverse"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/descent-sets.svg" width="100%" alt="Descent sets of a permutation and its inverse"></a>
<p><b><a href="descent-sets-inverse">Descent sets of a permutation and its inverse</a></b><br>
Almost every pair of subsets occurs, so Stanley's growth rate is L = 4.<br>
<sub><a href="descent-sets-inverse/paper">paper</a> · <a href="descent-sets-inverse/lean">Lean</a> · <a href="descent-sets-inverse/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="alternating-sum-positivity"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/alternating-sum.svg" width="100%" alt="An alternating sum that is never negative"></a>
<p><b><a href="alternating-sum-positivity">An alternating sum that is never negative</a></b><br>
Abdesselam's sum L(u,a,b,n) is nonnegative, and Taylor's and Hucht's conjectures follow.<br>
<sub><a href="alternating-sum-positivity/paper">paper</a> · <a href="alternating-sum-positivity/lean">Lean</a> · <a href="alternating-sum-positivity/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="symmetric-polynomial-ratio"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/symmetric-ratio.svg" width="100%" alt="A ratio of symmetric polynomials"></a>
<p><b><a href="symmetric-polynomial-ratio">A ratio of symmetric polynomials</a></b><br>
Ait-Haddou's ratio of complete homogeneous symmetric polynomials increases, for every degree and position.<br>
<sub><a href="symmetric-polynomial-ratio/paper">paper</a> · <a href="symmetric-polynomial-ratio/lean">Lean</a> · <a href="symmetric-polynomial-ratio/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="even-and-odd-dyck-paths"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/dyck-signs.svg" width="100%" alt="Even and odd Dyck paths"></a>
<p><b><a href="even-and-odd-dyck-paths">Even and odd Dyck paths</a></b><br>
Weight a Dyck path by its valley positions: even minus odd is the number of symmetric paths. Cigler's question, a combinatorial proof.<br>
<sub><a href="even-and-odd-dyck-paths/paper">paper</a> · <a href="even-and-odd-dyck-paths/lean">Lean</a> · <a href="even-and-odd-dyck-paths/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="sylow-cycle-polynomials"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/sylow.svg" width="100%" alt="Counting cycles in a Sylow 2-subgroup"></a>
<p><b><a href="sylow-cycle-polynomials">Counting cycles in a Sylow 2-subgroup</a></b><br>
The two factors Stanley observed are irreducible over the rationals at every level.<br>
<sub><a href="sylow-cycle-polynomials/paper">paper</a> · <a href="sylow-cycle-polynomials/lean">Lean</a> · <a href="sylow-cycle-polynomials/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="half-window-sequence"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/half-window.svg" width="100%" alt="A sequence that looks back half way"></a>
<p><b><a href="half-window-sequence">A sequence that looks back half way</a></b><br>
If a(n) drops by a(⌊n/2⌋)/n at each odd step, then n a(n) tends to 1/(1 − ln 2), as a commenter guessed from the digits.<br>
<sub><a href="half-window-sequence/paper">paper</a> · <a href="half-window-sequence/lean">Lean</a> · <a href="half-window-sequence/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="precarious-necklaces"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/precarious.svg" width="100%" alt="Precarious necklaces"></a>
<p><b><a href="precarious-necklaces">Precarious necklaces</a></b><br>
The shortest necklace with no rotational symmetry that gains one whenever a colour is removed has 2m·Pₘ beads for 2m colours and Pₘ(2m·pₘ₊₁ + 1) for 2m + 1, Pₘ the product of the first m primes; Weiss's question.<br>
<sub><a href="precarious-necklaces/paper">paper</a> · <a href="precarious-necklaces/lean">Lean</a> · <a href="precarious-necklaces/verify">code</a></sub></p>
</td>
<td width="50%" valign="top">
<a href="dao-cyclic-frobenius"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/dao-frobenius.svg" width="100%" alt="The Frobenius number of Dao's cyclic semigroups"></a>
<p><b><a href="dao-cyclic-frobenius">The Frobenius number of Dao's cyclic semigroups</a></b><br>
With xᵢ = 1 + aᵢ + aᵢaᵢ₊₁ + ⋯ (indices cyclic), the semigroup ⟨x₁, …, xₙ⟩ misses exactly up to (n − 1)(a₁⋯aₙ − 1), extending ab − 1 for two generators; Hailong Dao's question.<br>
<sub><a href="dao-cyclic-frobenius/paper">paper</a> · <a href="dao-cyclic-frobenius/lean">Lean</a> · <a href="dao-cyclic-frobenius/verify">code</a></sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="cigler-hankel-paths"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/cigler-paths.svg" width="100%" alt="Hankel determinants of weighted paths"></a>
<p><b><a href="cigler-hankel-paths">Hankel determinants of weighted paths</a></b><br>
Cigler's Hankel determinants of Motzkin path counts equal the determinant of an explicit band matrix, for all k and n, and do not depend on the horizontal weight c.<br>
<sub><a href="cigler-hankel-paths/paper">paper</a> · <a href="cigler-hankel-paths/lean">Lean</a> · <a href="cigler-hankel-paths/verify">code</a></sub></p>
</td>
<td width="50%"></td>
</tr>
</table>

### Open problems settled, verified by computation

Proved by exhaustive search with independent cross-checks, or by hand with independent machine checks and at most parts in Lean.

<table>
<tr>
<td width="50%" valign="top">
<a href="contact-tracing-reproduction-number"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/contact-tracing-reproduction-number.svg" width="100%" alt="Does more contact tracing always lower the reproduction number?"></a>
<p><b><a href="contact-tracing-reproduction-number">Does more contact tracing always lower the reproduction number?</a></b><br>
Some infected people are found by testing, and their contacts are then traced at once, each with a fixed probability. Zhang and Britton defined an individual reproduction number for this epidemic and conjectured in 2022 that it falls when more contacts are traced and when more people are tested. It does; the proof uses a formula that follows from their paper of 2025, and the formula printed in 2022 has a slip. They also said that this number is not the average over the people infected while the epidemic grows. That average, now with a formula, is larger as long as the epidemic grows, and it falls with more tracing too. Whether it always falls with more testing is open.<br>
<sub><a href="contact-tracing-reproduction-number/paper">paper</a> · <a href="contact-tracing-reproduction-number/lean">Lean</a> · <a href="contact-tracing-reproduction-number/verify">code</a> · The conjecture in Lean 4; for the average, the inequalities in Lean and the limit formulas argued on paper; numbers recomputed by a separate program and compared with simulations</sub></p>
</td>
<td width="50%" valign="top">
<a href="two-valued-matrix-groups"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/two-valued-matrix-groups.svg" width="100%" alt="A group of two-valued matrices that needs more letters than rows"></a>
<p><b><a href="two-valued-matrix-groups">A group of two-valued matrices that needs more letters than rows</a></b><br>
Take a group of real n × n matrices under multiplication whose entries take only two values; its identity may be a singular matrix. Must it be a group of permutations of n letters? Philip Weiss asked this on MathOverflow in 2026. The answer is no: there is a group of 64 × 64 matrices with all entries ±1/4 that is a permutation group on 96 letters and on no fewer. The answer is yes when n is prime and when n is between 2 and 8.<br>
<sub><a href="two-valued-matrix-groups/paper">paper</a> · <a href="two-valued-matrix-groups/lean">Lean</a> · <a href="two-valued-matrix-groups/verify">code</a> · Both theorems in Lean 4 with standard axioms, sizes 6 and 8 in Lean only; the counterexample also by separate programs and a GAP search</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="tournament-capture-time"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/tournament-capture-time.svg" width="100%" alt="Cops can need a long time to win on a tournament"></a>
<p><b><a href="tournament-capture-time">Cops can need a long time to win on a tournament</a></b><br>
In a tournament every two vertices are joined by one arrow. Cops and a robber move along the arrows in turn, and the smallest team of cops that can always win does so in some number of rounds. Slívová asked in 2015 whether one constant bounds that number for every tournament. No constant does: for each fixed k ≥ 2 there are tournaments on n vertices where k cops need about n^(k+1) rounds, the largest order possible on any graph. The cops hold the digits of a counter that no round can lower by more than one.<br>
<sub><a href="tournament-capture-time/paper">paper</a> · <a href="tournament-capture-time/verify">code</a> · Proof on paper for every k, checked by a second model; two-cop capture times on six tournaments by an exact solver; no Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="catching-the-centroid"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/centroid-circle.svg" width="100%" alt="Catching the centroid"></a>
<p><b><a href="catching-the-centroid">Catching the centroid</a></b><br>
A circle on a random diameter of a convex region surrounds a given interior point with probability at most 1/3 + (ln 3)/6 ≈ 0.5164, and only the centre of an equilateral triangle attains this. Ethan Bolker conjectured it on Mathematics Stack Exchange.<br>
<sub><a href="catching-the-centroid/paper">paper</a> · <a href="catching-the-centroid/lean">Lean</a> · <a href="catching-the-centroid/verify">code</a> · Reduction to triangles by hand; triangles by an exhaustive search in interval arithmetic; only the weaker bound 14/27 in Lean</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="touching-pairs-of-curves"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/touching-pairs-of-curves.svg" width="100%" alt="Curves that pairwise meet exactly once can have superlinearly many touching pairs"></a>
<p><b><a href="touching-pairs-of-curves">Curves that pairwise meet exactly once can have superlinearly many touching pairs</a></b><br>
Take n arcs in the plane, every two meeting in exactly one point, no three through a point, and count the pairs that touch rather than cross. Pach conjectured that there are O(n) of them; it was known for x-monotone arcs and when the endpoints lie in boundedly many faces. It is false. For every d there are 2^d such arcs, all starting on a common circle, whose touching graph is the d-dimensional cube: ½ n log₂ n touching pairs, every arc touching log₂ n others, and at least ¼ n log₂ n for every n. The arcs come from a rotation system with explicit local rules; a four-label lemma reduces its sphericity to diagrams on four labels, and a finite closure checks every such restriction in every dimension at once. When all the arcs start on one closed curve and stay on one side of it, as here, n log n is the true order: a matching upper bound is new in version 2. For arbitrary arcs the best upper bound stays O(n^(3/2)).<br>
<sub><a href="touching-pairs-of-curves/paper">paper</a> · <a href="touching-pairs-of-curves/verify">code</a> · Proofs on paper, refereed by a second model with a fix check; the finite closure computed by two programs with no shared code (445 and 533 states, the same 246 four-label diagrams); full diagrams to d = 8; the finite search behind the upper bound done by two programs with no shared code; 122 altered rule sets and 23 planted errors rejected; no Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="heron-primitive-area-perimeter"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/heron-primitive-area-perimeter.svg" width="100%" alt="Primitive Heron triangles with a common perimeter and area"></a>
<p><b><a href="heron-primitive-area-perimeter">Primitive Heron triangles with a common perimeter and area</a></b><br>
The triangles (24, 37, 37), (29, 29, 40) and (25, 34, 39) have coprime sides, perimeter 98 and area 420. Without coprimality any number of integer triangles can share a perimeter and an area; Bremner (2006) asked how many primitive ones can, and knew no four. Infinitely many pairs (P, A) carry at least five: five rows of quadratic forms in six linear factors share one square condition, an elliptic quartic, and a rational point of infinite order on it, approximated at the real place and finitely many primes, keeps all five triangles primitive after one division. Each of the counts 1, 2 and 3 also occurs exactly, infinitely often, by moving six primes of a finite example with Green, Tao and Ziegler's theorem. On any ray A = rP²/4 the count is eventually at most 2^(ρ−1), so unbounded counts, if they exist, must use infinitely many rays.<br>
<sub><a href="heron-primitive-area-perimeter/paper">paper</a> · <a href="heron-primitive-area-perimeter/lean">Lean</a> · <a href="heron-primitive-area-perimeter/verify">code</a> · Proofs on paper, refereed by a second model with a fix check; in Lean 4: every identity, the seed's square condition and gcds, the certificates' data and the curve model (31 theorems, 12 mutants rejected); exact counts and the seed by two programs with no shared code; infinite order and ranks in PARI/GP; 24 planted errors in the programs rejected</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="n-times-divisor-count"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/n-times-divisor-count.svg" width="100%" alt="Primitive solutions of m d(m) = n d(n) and symmetric primes"></a>
<p><b><a href="n-times-divisor-count">Primitive solutions of m d(m) = n d(n) and symmetric primes</a></b><br>
18 d(18) = 27 d(27) = 108, where d counts divisors. Multiplying both sides by a coprime number gives more solutions, so Guy asked (Unsolved Problems in Number Theory, B12) whether there are infinitely many primitive ones. There are. For primes p &lt; q, a solution with m/n = p/q exists exactly when {p, q} is a symmetric pair, gcd(p − 1, q − 1) = q − p, or {2, 3}, and then m = p^x q^(qx−1), n = p^(x−1) q^(qx) with x = (p − 1)/(q − p) is the only primitive one. Banks, Pollack and Pomerance (2019) give infinitely many symmetric pairs.<br>
<sub><a href="n-times-divisor-count/paper">paper</a> · <a href="n-times-divisor-count/lean">Lean</a> · <a href="n-times-divisor-count/verify">code</a> · Proof on paper, refereed by a second model; in Lean 4: the reduction, existence and uniqueness, and the theorem from the Banks–Pollack–Pomerance lemma taken as a stated hypothesis; an independent Python recount to n = 300,000 against OEIS A338385; 11 planted errors in the programs and 16 in Lean rejected</sub></p>
</td>
<td width="50%" valign="top">
<a href="right-triangle-area-plus-perimeter"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/right-triangle-area-plus-perimeter.svg" width="100%" alt="Right triangles with a given area plus perimeter"></a>
<p><b><a href="right-triangle-area-plus-perimeter">Right triangles with a given area plus perimeter</a></b><br>
The right triangles (18, 80, 82) and (25, 60, 65) both have area plus perimeter 900. An early Greek manuscript, printed with Heron's Geometrica, asks for the right triangle whose area plus perimeter is a given number and solves it by writing the number as the semiperimeter times the inradius plus two. Almost every attained value belongs to exactly one triangle: the triangles up to X whose value is shared number O(√X (log X)^(1−1/500)), against about 0.2657 √X log X in all. A square sieve with the Weil bound and the multiplicative large sieve does the work. Shared values are still not rare: an explicit polynomial family gives at least (X/7776)^(1/10) − 2 of them up to X, and a census of all 260,500,604 triangles to 10¹⁵ finds 98 values shared by three and none by four.<br>
<sub><a href="right-triangle-area-plus-perimeter/paper">paper</a> · <a href="right-triangle-area-plus-perimeter/lean">Lean</a> · <a href="right-triangle-area-plus-perimeter/verify">code</a> · Density theorem on paper, refereed by a second model; in Lean 4: the collision identity and the polynomial family; census in C with an independent Python recheck to 10⁹; 15 planted errors in the programs and 11 in Lean rejected</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="consecutive-squares-jonquieres"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/consecutive-squares-jonquieres.svg" width="100%" alt="A number and its square as sums of two consecutive squares, and de Jonquières' generalisation"></a>
<p><b><a href="consecutive-squares-jonquieres">A number and its square as sums of two consecutive squares, and de Jonquières' generalisation</a></b><br>
5 = 1² + 2² and 25 = 3² + 4². In 1878 de Jonquières claimed that 5 is the only number larger than 1 with this property, and that a number and its square can both be x² + t(x+1)² only for t in {1, 2, 4, 5, 7, 9}, with one number each; Dickson records that his proof covers only prime y. The first claim is true. The second fails twice over: 21 = (−2)² + 17·1² and 21² = 4² + 17·5², 309 = 1² + 77·2² and 309² = 34² + 77·35², and t = 7 has two numbers, 11 and 781. For every t ≤ 150 the solutions are found exactly: a gcd argument leaves finitely many conics, and their parametrisations lead to quartic Thue equations.<br>
<sub><a href="consecutive-squares-jonquieres/paper">paper</a> · <a href="consecutive-squares-jonquieres/lean">Lean</a> · <a href="consecutive-squares-jonquieres/verify">code</a> · Proof on paper, refereed by a second model; in Lean 4: the reduction, the square case, the counterexamples and the identities of the t = 1 proof; conics and quartic Thue equations solved by PARI/GP's unconditional solver, with and without congruence filters; an independent Python search; 14 planted errors in the programs and 11 in Lean rejected</sub></p>
</td>
<td width="50%" valign="top">
<a href="catalan-three-prime-squares"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/catalan-three-prime-squares.svg" width="100%" alt="Almost-prime points on Catalan's spheres x² + y² + z² = 3m²"></a>
<p><b><a href="catalan-three-prime-squares">Almost-prime points on Catalan's spheres x² + y² + z² = 3m²</a></b><br>
Catalan claimed in 1877 that three times any odd square prime to 5 is a sum of the squares of three primes other than 2 and 3: 3·9² = 5² + 7² + 13². It fails for m = 1 and 3 and holds up to 60 000; for large m it is a thin case of Hua's open conjecture. With primes replaced by almost-primes it is now proved: for every large odd m prime to 5 there are ≫ m^(1−ε) points with at most 8 prime factors in each coordinate and 16 in all, and for a positive proportion of m at most 5 in each and 8 in all, against 27 and 67 for general n. The points are a(i+j+k)ā for quaternions a of norm m, so their distribution modulo d comes from weight-two modular forms and the Ramanujan bound.<br>
<sub><a href="catalan-three-prime-squares/paper">paper</a> · <a href="catalan-three-prime-squares/lean">Lean</a> · <a href="catalan-three-prime-squares/verify">code</a> · Proof on paper, refereed by a second model with three fix checks; the sieve constants certified in exact arithmetic and recomputed in floating point; the search to 60 000 confirmed to 10 000 by a second program; in Lean 4: the elementary layer; 28 planted errors rejected</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="square-plus-cube-exact-k"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/square-plus-cube-exact-k.svg" width="100%" alt="Integers that are a square plus a cube in exactly k ways"></a>
<p><b><a href="square-plus-cube-exact-k">Integers that are a square plus a cube in exactly k ways</a></b><br>
The number 2·553350⁶ is x² + y³ with x, y ≥ 1 in exactly two ways. The number of such representations is known to be unbounded; exact counts need more. For every k ≥ 0 infinitely many N have exactly k. On Y² = X³ + 2 let D_n be the square root of the denominator of X(nP), P = (−1, 1): then 2D_n⁶ has exactly as many representations as n has divisors m with X(mP) < 0. Those points fill the middle third of the real curve, between its two real points of order 3, so the divisors that count are read off from ternary digits, and Vinogradov's theorem on primes p with pθ mod 1 in a given interval produces every count.<br>
<sub><a href="square-plus-cube-exact-k/paper">paper</a> · <a href="square-plus-cube-exact-k/lean">Lean</a> · <a href="square-plus-cube-exact-k/verify">code</a> · Proof on paper, refereed by a second model; in Lean 4: the reduction to the curve, the count formula and the main theorems, from the cited inputs (Mordell–Weil group, strong divisibility, growth, the middle-third lemma, Vinogradov, Siegel) taken as hypotheses; the curve data and height constants certified in PARI/GP and the counts for k ≤ 4 by two programs with no shared code; 15 planted errors in the programs and 12 in Lean rejected</sub></p>
</td>
<td width="50%" valign="top">
<a href="heron-equal-area-perimeter-exact-k"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/heron-equal-area-perimeter-exact-k.svg" width="100%" alt="Exactly k Heron triangles with the same perimeter and area"></a>
<p><b><a href="heron-equal-area-perimeter-exact-k">Exactly k Heron triangles with the same perimeter and area</a></b><br>
The triangles (315, 420, 525) and (287, 468, 505) share perimeter 1260 and area 66150, and no other integer triangle does. Schinzel (1996) and van Luijk (2007) showed that arbitrarily many integer triangles can share a perimeter and an area; exact counts need more. For every k ≥ 0 infinitely many pairs (P, A) are shared by exactly k of them. On y² = x³ − 189x − 999 let D_n be the square root of the denominator of x(nG′), G′ = (−8, 1): for odd n, perimeter 12D_n and area 6D_n² belong to exactly as many triangles as n has divisors. The triangles live on a bounded oval, so strong divisibility and a height estimate suffice, with no primitive divisor theorem.<br>
<sub><a href="heron-equal-area-perimeter-exact-k/paper">paper</a> · <a href="heron-equal-area-perimeter-exact-k/lean">Lean</a> · <a href="heron-equal-area-perimeter-exact-k/verify">code</a> · Proof on paper, refereed by a second model; in Lean 4: the model, the isogeny algebra, the count formula and the main theorems, from the cited inputs (Mordell–Weil group, the odd-multiples lemma, Vélu, strong divisibility, growth) taken as hypotheses; the curve data and height constants certified in PARI/GP and the counts for odd n ≤ 9 by two programs with no shared code; 15 planted errors in the programs and 15 in Lean rejected</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="graceful-spectrum"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/graceful-spectrum.svg" width="100%" alt="Every finite set is the graceful spectrum of a connected graph"></a>
<p><b><a href="graceful-spectrum">Every finite set is the graceful spectrum of a connected graph</a></b><br>
Label the vertices of a graph with m edges by distinct numbers from 0 to k+m−1 so that the differences along the edges are exactly k, k+1, …, k+m−1. A graph may allow this for some k and not for others: the triangle allows only k = 1. Slater conjectured that every finite set of positive integers is the set of allowed k for some graph (Graph Theory: Favorite Conjectures and Open Problems 1, 2016). It is, and the graph can be connected. A sparse random bipartite graph is so rigid that, for each k, it has essentially one candidate labelling; planted vertices make two labels collide for each unwanted k, and a triangle excludes all larger k. The proof shows that such a graph exists and does not name one.<br>
<sub><a href="graceful-spectrum/paper">paper</a> · <a href="graceful-spectrum/verify">code</a> · Proof on paper, not formalised, checked line by line and refereed by a second model; the intended labelling tested by computer on 40 random sets, 480 planted errors rejected; the rigidity of the random graph is not computer-checked</sub></p>
</td>
<td width="50%" valign="top">
<a href="taxicab-exact-k"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/taxicab-exact-k.svg" width="100%" alt="Integers that are sums of two positive cubes in exactly k ways"></a>
<p><b><a href="taxicab-exact-k">Integers that are sums of two positive cubes in exactly k ways</a></b><br>
1729 is a sum of two positive cubes in two ways, and it is classical that some integer is such a sum in at least r ways, for every r. The usual construction clears denominators and may create representations nobody asked for, so it does not give exact counts. For every k ≥ 0 infinitely many integers have exactly k representations. For k ≥ 1 take the first k multiples of (2, 1) with positive coordinates on u³ + v³ = 9, let D be the least common multiple of their denominators, and use 9D³. Every later multiple has a new prime in its denominator (Everest, Ingram and Stevens), so it cannot contribute.<br>
<sub><a href="taxicab-exact-k/paper">paper</a> · <a href="taxicab-exact-k/lean">Lean</a> · <a href="taxicab-exact-k/verify">code</a> · Proof on paper, with the primitive divisor theorem cited, refereed by a second model; in Lean 4: the coordinate change, the counting lemmas and the main theorems for sums and differences, from the cited inputs (Mordell–Weil group, Everest–Ingram–Stevens, infinitely many positive and mixed indices) taken as hypotheses; the curve data checked in PARI/GP and the counts for k ≤ 3 by two programs with no shared code; 26 planted errors in the programs and 15 in Lean rejected</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="fermat-equal-area-exact-k"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/fermat-equal-area-exact-k.svg" width="100%" alt="Areas shared by exactly k Pythagorean triangles"></a>
<p><b><a href="fermat-equal-area-exact-k">Areas shared by exactly k Pythagorean triangles</a></b><br>
Fermat wrote to Mersenne in 1643 that as many right triangles with integer sides and one common area can be found as one pleases. Exact counts need more, since scaling rational triangles to integers can create extra ones. For every k ≥ 0 infinitely many integers are the area of exactly k such triangles. On y² = x³ − 36x take the multiples nQ of Q = (25/4, −35/8), and let eₙ be half the square root of the denominator of x(nQ): the area 6eₙ² belongs to exactly as many triangles as n has divisors. For n = 2 this is 29400, the area of (210, 280, 350) and (49, 1200, 1201) only.<br>
<sub><a href="fermat-equal-area-exact-k/paper">paper</a> · <a href="fermat-equal-area-exact-k/verify">code</a> · Proof on paper, with two theorems on elliptic divisibility sequences cited, refereed by a second model; the curve data checked in PARI/GP and the counts for n ≤ 6 by a separate Python program; 26 planted errors rejected; not formalised</sub></p>
</td>
<td width="50%" valign="top">
<a href="restricted-overpartitions"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/overpartition-blocks.svg" width="100%" alt="Two conjectures of Alanazi and Saikia on restricted overpartitions"></a>
<p><b><a href="restricted-overpartitions">Two conjectures of Alanazi and Saikia on restricted overpartitions</a></b><br>
In an overpartition the first copy of each part may be overlined. Count those of n with no part divisible by ℓ and no overlined part divisible by μ. Alanazi and Saikia conjectured in December 2026 that for (13, 2) the count at 4·13ᵏm − 1 is divisible by 13ᵏ, and that for (7, 4) the count at 4·7ᵏm − 1 is divisible by 7 to the power 1 + ⌊k/2⌋, for all k and m. Both hold, and neither exponent can be raised. Keeping every p-th coefficient acts as an infinite matrix on a family of modular functions; a trace bound and a recurrence reduce it to a finite computation, after which one small block decides how many factors of p each step gains.<br>
<sub><a href="restricted-overpartitions/paper">paper</a> · <a href="restricted-overpartitions/lean">Lean</a> · <a href="restricted-overpartitions/verify">code</a> · Lean 4 for the last part of the congruence proof only; two programs for the congruences, one for the exactness, tested on 200 direct values; 14 planted errors rejected; refereed by a second model</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="round-robin-borda"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/round-robin-borda.svg" width="100%" alt="Round robin is the optimal draft for any number of agents"></a>
<p><b><a href="round-robin-borda">Round robin is the optimal draft for any number of agents</a></b><br>
Agents pick their favourite remaining item in a fixed order, before anyone's rankings are known. Which order maximises the expected total Borda score? Bouveret and Lang asked in 2011 whether strict alternation is optimal for every number of agents and items; Kalinowski, Narodytska and Walsh proved it for two agents in 2013 and asked again. It is, for sincere play: the optimal orders are exactly the prefixes of a repeated permutation. Give each agent a state that shrinks by r/(r + 1) when it picks; expected welfare is m + 1 times the sum of the states. If an optimal order passes over the largest state, either swapping the first two turns or renaming two agents throughout gains, so the largest state always picks next, and that is round robin.<br>
<sub><a href="round-robin-borda/paper">paper</a> · <a href="round-robin-borda/lean">Lean</a> · <a href="round-robin-borda/verify">code</a> · Lean 4 for the Borda theorem, average over all profiles and both directions, standard axioms, 8 planted errors rejected; Section 4 extensions on paper; exact enumeration and two independent rechecks</sub></p>
</td>
<td width="50%" valign="top">
<a href="simple-22gon-invisible-points"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/simple-22gon-invisible-points.svg" width="100%" alt="A simple 22-gon with two mutually invisible points"></a>
<p><b><a href="simple-22gon-invisible-points">A simple 22-gon with two mutually invisible points</a></b><br>
In a room whose walls are mirrors, with light absorbed at the corners, can two points fail to light each other? Tokarsky built a 26-sided room in 1995 and asked how few sides it can take; Castro found a simple 24-gon, and de Winter and Tokarsky asked in 2026 whether fewer than 24 is possible. It is: a simple 22-gon of 15 unit squares. The room is three mirror copies of a five-square tile, but light passes through four corners of the tile; a five-letter colouring that every light path must respect, with a half-turn at those corners, keeps P and Q apart. Whether fewer than 22 sides is possible stays open.<br>
<sub><a href="simple-22gon-invisible-points/paper">paper</a> · <a href="simple-22gon-invisible-points/verify">code</a> · No Lean; proof by hand, checked line by line by a second model and refereed; every finite datum of the note checked exactly from its TeX source, 18 planted errors all rejected</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="ivrii-period-five"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/ivrii-period-five.svg" width="100%" alt="Ivrii's conjecture for period five: no five-reflective complex billiards"></a>
<p><b><a href="ivrii-period-five">Ivrii's conjecture for period five: no five-reflective complex billiards</a></b><br>
Ivrii conjectured that in a billiard table with smooth boundary the periodic orbits form a set of measure zero. Glutsyuk reduced tables bounded by analytic arcs to complex billiards and conjectured that no complex analytic planar billiard has an open set of k-periodic orbits for odd k, proving k = 3 and the algebraic case away from the isotropic points. This settles k = 5 for all analytic mirrors, circles included. Pushing one edge of an orbit to an isotropic line sends the other vertices to infinity at rates that would have to satisfy u² = u + 1, which has no rational root; for transcendental mirrors a signed perimeter places the billiard in an algebraic family and a weight on meromorphic differentials replaces degrees. So five-periodic orbits have measure zero on every planar table bounded by finitely many analytic arcs, and, with Fierobe's smooth-to-analytic reduction, smooth arcs.<br>
<sub><a href="ivrii-period-five/paper">paper</a> · <a href="ivrii-period-five/verify">code</a> · No Lean (the analytic geometry is not in Mathlib); proofs by hand, each re-derived by a second model, cold-checked and refereed; symbolic checks that assert their conclusions</sub></p>
</td>
<td width="50%" valign="top">
<a href="stembridge-two-row-tp2-all-n"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/stembridge-alln.svg" width="100%" alt="Two-row monomial immanants are nonnegative on TP₂ matrices"></a>
<p><b><a href="stembridge-two-row-tp2-all-n">Two-row monomial immanants are nonnegative on TP₂ matrices</a></b><br>
Stembridge asked in 1992 whether nonnegative 2 × 2 minors are enough to make a monomial immanant φ^λ[A] of a two-row shape nonnegative; for λ = (a,b) it says that ab times the total weight of permutations of cycle type (a,b) is at least n times that of the n-cycles. They are enough, for every two-row shape and every n. In a multiplicative parametrisation each n-cycle with a marked vertex splits its weight into portions along two trajectories, the switch-and-rewind map of Ganesh and Nguyen sends each portion to a permutation of type (a,b), and a nesting property of the rectangles swept by the switches shows that no recipient is overpaid.<br>
<sub><a href="stembridge-two-row-tp2-all-n/paper">paper</a> · <a href="stembridge-two-row-tp2-all-n/lean">Lean</a> · <a href="stembridge-two-row-tp2-all-n/verify">code</a> · The case a > b ≥ 2 in Lean 4, character identity cited; two independently written exhaustive audits</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="sun-series-one-over-pi"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/sun-series.svg" width="100%" alt="Four of Zhi-Wei Sun's series for 1/π"></a>
<p><b><a href="sun-series-one-over-pi">Four of Zhi-Wei Sun's series for 1/π</a></b><br>
Let Fₙ(x) = Σₖ C(n,k)C(n+2k,2k)C(2k,k)xⁿ⁻ᵏ. Sun conjectured four series Σ(αn+β)C(2n,n)Fₙ(x)tⁿ for 1/π, two in 2011–12 and two in 2020, such as Σ (357n+103)C(2n,n)Fₙ(−324)/2160ⁿ = 90/π; van Hoeij, Tsai and Ye listed them as open in 2024. All four hold. At fixed x the generating function satisfies an equation of order four, and a search finds none of order three; but along rational curves through Sun's points, with x and t moving together, it satisfies a symmetric square parametrised by an eta quotient of level 30 or 10. His points become complex multiplication points, modular equations of degrees 2, 5 and 7 give the constants, and one more identity turns his weight n into the derivative along the curve.<br>
<sub><a href="sun-series-one-over-pi/paper">paper</a> · <a href="sun-series-one-over-pi/verify">code</a> · No Lean; computer-assisted: exact certificates (SymPy, PARI/GP) past valence and polar bounds, a separate recheck sharing no code (partly numerical), 28 mutants; proof found by Codex, checked by two models</sub></p>
</td>
<td width="50%" valign="top">
<a href="three-paths-bijection"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/three-paths.svg" width="100%" alt="A bijection for three dominated lattice paths"></a>
<p><b><a href="three-paths-bijection">A bijection for three dominated lattice paths</a></b><br>
Count triples of lattice paths from (0,0) to (m,n) in which the second and third stay weakly below the first. Kreweras and Niederhausen found (m+n+1)!(2m+2n+1)!/((m+1)!(2m+1)!(n+1)!(2n+1)!) by algebra, and Stanley's Bijective Proof Problem 235 asks for a bijection. Here is one: write a short binary word twice around a circle above a long one, cut where the walk first reaches its lowest point, swap two bits, and the walk now has exactly two places to start that stay positive. When those two starts are opposite, the circle is a triple of paths.<br>
<sub><a href="three-paths-bijection/paper">paper</a> · <a href="three-paths-bijection/lean">Lean</a> · <a href="three-paths-bijection/verify">code</a> · Fully formalised in Lean 4: the bijection, identity (2) and formula (1) for all m, n; a program written from the text and an independent bit-string check</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="gaussian-tetrahedron-quantiser"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/tarpey.svg" width="100%" alt="The best four points for a three-dimensional Gaussian"></a>
<p><b><a href="gaussian-tetrahedron-quantiser">The best four points for a three-dimensional Gaussian</a></b><br>
Which four points best quantise a standard Gaussian vector in three dimensions, sending each sample to its nearest point so as to keep the mean squared error smallest? Tarpey conjectured a regular tetrahedron centred at the origin (the planar case is Gou and Long's), and it is. The problem reduces to one inequality: for four unit vectors uᵢ and any shift y, the expected maximum of ⟨G + y, uᵢ⟩ is at most √(|y|² + w²). At y = 0 this is the simplex mean width inequality. For small shifts a Lorentz boost of the sphere lets the four-cap theorem of Fejes Tóth apply at every cap height; for larger shifts soft covers are certified in interval arithmetic, and beyond |y| = 5.5 one rational evaluation suffices. Equality holds only for the centred regular tetrahedron.<br>
<sub><a href="gaussian-tetrahedron-quantiser/paper">paper</a> · <a href="gaussian-tetrahedron-quantiser/verify">code</a> · No Lean; computer-assisted: interval-arithmetic covers (Arb at 100 bits and 600-digit intervals) and exact rational checks, each with an independent recheck sharing no code; checked by two models</sub></p>
</td>
<td width="50%" valign="top">
<a href="happy-edge-redrawing"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/happy-edge.svg" width="100%" alt="A happy edge is never redrawn"></a>
<p><b><a href="happy-edge-redrawing">A happy edge is never redrawn</a></b><br>
Two plane drawings of a graph with the same vertices can sometimes be joined by redrawing one edge at a time, keeping the drawing plane at every step. Goetze, Sommer and Ueckerdt asked whether a shortest such sequence ever moves an edge drawn the same way at both ends. It never does. Unroll the sphere around the edge into a strip: every edge not touching its endpoints winds around them with zero net turn, so its lift starts and ends in the central band, and one map squeezing the whole strip into that band carries every curve of the sequence across at once. Each step on the happy edge becomes a repetition, so the sequence gets exactly that many steps shorter.<br>
<sub><a href="happy-edge-redrawing/paper">paper</a> · <a href="happy-edge-redrawing/lean">Lean</a> · In Lean 4 for the analytic and combinatorial core (standard axioms, 12 mutants); the topological frame cited or argued in the paper; checked step by step by two models</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="involution-grothendieck-transition"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/inv-groth.svg" width="100%" alt="Transition equations for involution Grothendieck polynomials"></a>
<p><b><a href="involution-grothendieck-transition">Transition equations for involution Grothendieck polynomials</a></b><br>
Schubert and Grothendieck polynomials obey transition equations, and these drive the proofs of their pipe dream formulas. For the involution Grothendieck polynomials, the K-theory analogues indexed by involutions, Marberg, Morales and Yu and Hamaker and Weigandt note that no such equations had been written down. They hold for every involution and every orbit: multiplying by 1 + βx_{j⊕k} carries a weighted sum below the orbit to a weighted sum above it. The index sets are not closures of the Monk covers, which are too large, but the involutions whose rank matrix changes only where the covers raise it. Version 2 uses them to prove the bumpless pipe dream formula conjectured by Marberg, Morales and Yu.<br>
<sub><a href="involution-grothendieck-transition/paper">paper</a> · <a href="involution-grothendieck-transition/lean">Lean</a> · <a href="involution-grothendieck-transition/verify">code</a> · The transition formula in Lean 4, with only the cited results as hypotheses (standard axioms, 9 mutants); the pipe dream formula by hand; exact polynomial identities (up to size 8, and size 7 for the pipe dream formula) in two programs sharing no code</sub></p>
</td>
<td width="50%" valign="top">
<a href="pang-bpd-bijection"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/pang-bpd.svg" width="100%" alt="Pang's map on symmetric bumpless pipe dreams is a bijection"></a>
<p><b><a href="pang-bpd-bijection">Pang's map on symmetric bumpless pipe dreams is a bijection</a></b><br>
Two expansions of the fpf-involution Schubert polynomial run over two families: reduced bumpless pipe dreams fixed by transposition, and the fpf-involution pipe dreams of Hamaker, Marberg and Pawlowski. Pang conjectured in 2022 that his symmetric version of the Gao–Huang bijection matches them one to one; Hamaker and Weigandt list it as the reduced case of their Problem 7.2. True for every fixed-point-free involution. The two mirrored column moves of each shift always stop in the same row, even when the moved rectangle crosses the diagonal, and consecutive steps from the same row pop smaller and smaller columns, by an invariant on the vertical runs the previous step left behind.<br>
<sub><a href="pang-bpd-bijection/paper">paper</a> · <a href="pang-bpd-bijection/lean">Lean</a> · <a href="pang-bpd-bijection/verify">code</a> · In Lean 4 except two cited results (Hamaker–Marberg–Pawlowski Thm. 3.12 and the equal counts); two implementations sharing no code agree for n ≤ 10</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="hall-littlewood-three-rows"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/hl-three-rows.svg" width="100%" alt="Changing the Hall–Littlewood parameter from t to t+1 is positive"></a>
<p><b><a href="hall-littlewood-three-rows">Changing the Hall–Littlewood parameter from t to t+1 is positive</a></b><br>
Bhattacharya conjectured that the transition coefficients from modified Hall–Littlewood functions at parameter t+1 to those at t lie in Z≥0[t]; Bhattacharya, Dai, Hou and Tong proved hooks, two columns and a few column families. True for all partitions. Insert rows one at a time with Jing's operator corrected by deleting boxes first: inserting a long row and then deleting is positive by a Pieri rule, and the price of the correction is the series (1 − x)(1 − tx)/(1 − qx), whose x-coefficient q − 1 − t vanishes exactly at q = t+1. Version 3 adds unimodality for hooks, via a criterion: if W has nonnegative coefficients and all roots on the unit circle, then W(1+t) is log-concave.<br>
<sub><a href="hall-littlewood-three-rows/paper">paper</a> · <a href="hall-littlewood-three-rows/lean">Lean</a> · <a href="hall-littlewood-three-rows/verify">code</a> · Lemma 7.4, Theorem 7.2 and Corollary 7.3 in Lean 4; the rest proved by hand and checked step by step by two models; the recursion matches exact charge-statistic data for every pair with |μ| ≤ 15, and the finite cases of the hook theorem are checked exactly by two programs sharing no code</sub></p>
</td>
<td width="50%" valign="top">
<a href="three-row-pawns"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/pawns.svg" width="100%" alt="Removing pawns on three rows: only 3 × 3 is a second-player win"></a>
<p><b><a href="three-row-pawns">Removing pawns on three rows: only 3 × 3 is a second-player win</a></b><br>
Pawns stand on a 3 × n grid; a move removes any pawns from one row or one column, and whoever cannot move loses. This is the two-dimensional Nim of Eggleton, Fraenkel and Rothschild; boards with an even side were settled by symmetry, and odd boards only by computer for small n. For every odd n ≥ 5 the first player wins by clearing the top row from n − 3 columns. The proof describes the second-player wins exactly when at most three columns hold a top-row pawn, by an eventually periodic rule, and checks it for every size with a Presburger certificate in Z3.<br>
<sub><a href="three-row-pawns/paper">paper</a> · <a href="three-row-pawns/lean">Lean</a> · <a href="three-row-pawns/verify">code</a> · Lean 4 for the key step and odd n ≥ 5; Z3 certificate for all sizes, exact solver and independent audit on 93.5 million positions, move-elimination check</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="narrow-misere-dots-and-boxes"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/dots-boxes.svg" width="100%" alt="In misère Dots-and-Boxes on a strip, the first player needs only a quarter"></a>
<p><b><a href="narrow-misere-dots-and-boxes">In misère Dots-and-Boxes on a strip, the first player needs only a quarter</a></b><br>
In misère Dots-and-Boxes the player who completes fewer boxes wins. On a 1 × n strip the first player wins, and Collette, Demaine, Demaine and Langerman's 2015 strategy completes at most ⌊(n−1)/3⌋ boxes; they asked whether the second player can force that many. No: the same strategy, with its free choices fixed (answer an attack on the side set by its parity in the run, spend free moves defusing half-built traps), never completes more than ⌊(n−1)/4⌋. A potential counting the second player's threats falls with every box taken. Exact search: ⌊(n−1)/4⌋ is optimal up to n = 12.<br>
<sub><a href="narrow-misere-dots-and-boxes/paper">paper</a> · <a href="narrow-misere-dots-and-boxes/lean">Lean</a> · <a href="narrow-misere-dots-and-boxes/verify">code</a> · Theorem and corollary in Lean 4, the game itself included; exact solver to n = 12, strategy and potential checked on every turn, independent programs</sub></p>
</td>
<td width="50%" valign="top">
<a href="all-in-matching-stacks"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/all-in.svg" width="100%" alt="Matching a richer stack lowers the risk of going out first"></a>
<p><b><a href="all-in-matching-stacks">Matching a richer stack lowers the risk of going out first</a></b><br>
Three players bet all-in in random pairs: the poorer of the two stakes everything on a fair coin. Angel and Holmes conjectured that raising your stack to match a richer opponent always lowers your chance of being the first one out, although more money in general does not. True. Small and large third stacks follow from a game against an immortal opponent; the middle band is covered by an exact certificate of 70,373 convex cells, each certified by a truncated recursion with a proved tail bound, and re-checked by an independent program.<br>
<sub><a href="all-in-matching-stacks/paper">paper</a> · <a href="all-in-matching-stacks/verify">code</a> · Computer-assisted, no Lean; exact integer certificate and an independent checker sharing no code</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="digraph-placement-two-questions"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/digraph-hub.svg" width="100%" alt="Every value is a strongly connected Digraph placement game"></a>
<p><b><a href="digraph-placement-two-questions">Every value is a strongly connected Digraph placement game</a></b><br>
Clow and McKay asked whether some game values have no connected Digraph placement realisation. None: add a blue vertex joined both ways to everything. Moving there clears the board, a move Left never needs when Left already wins moving first, so the value is unchanged and the digraph becomes strongly connected, at the cost of one vertex for nonzero values (tight for integers 2 and above). The same note lists every value with exactly one blue vertex, answering Clow, Davies and McKay's Open Problem 5.3: a few families of numbers and one family of switches, with the least number of red vertices for each.<br>
<sub><a href="digraph-placement-two-questions/paper">paper</a> · <a href="digraph-placement-two-questions/lean">Lean</a> · <a href="digraph-placement-two-questions/verify">code</a> · Lemma 1, Theorem 2 and Theorem 3 in Lean 4; exact canonical-form checks and an independent exhaustive search of every position up to 5 vertices</sub></p>
</td>
<td width="50%" valign="top">
<a href="digraph-placement-nimbers"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/nimbers.svg" width="100%" alt="The nimber *n needs 2n vertices"></a>
<p><b><a href="digraph-placement-nimbers">The nimber *n needs 2n vertices</a></b><br>
In Digraph placement each player deletes a vertex of their colour and everything it points to. Clow and McKay built the nimber *n on 2n vertices and conjectured that nothing smaller works. True: in any Digraph placement game equal to *n, Left can make n moves in a row, each on its own blue vertex, and by colour symmetry Right can too. The engine is one tempo lemma: a position no better than *m for Left, but not at most *j for some j < m, gives Left j + 1 consecutive moves.<br>
<sub><a href="digraph-placement-nimbers/paper">paper</a> · <a href="digraph-placement-nimbers/lean">Lean</a> · <a href="digraph-placement-nimbers/verify">code</a> · Main results in Lean 4; three exact programs, two sharing no code with the first, every digraph up to 5 vertices</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="booby-trap-stars"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/booby-trap.svg" width="100%" alt="The partition strategy is optimal on every star"></a>
<p><b><a href="booby-trap-stars">The partition strategy is optimal on every star</a></b><br>
A defender hides one booby trap on a network; an attacker takes a connected piece and gains its length unless the trap is inside. Lidbetter and Lin solved symmetric and three-armed stars and conjectured that the attacker's partition strategy is optimal on every star and every tree. True for every star: a defender who spreads the trap near the centre with density W/(a − y)² makes every tail of a long arc starting inside its support pay exactly W, and then no connected piece beats the best partition of the star. Salim Rostami has since reported a proof for every tree (arXiv 2612.38048).<br>
<sub><a href="booby-trap-stars/paper">paper</a> · <a href="booby-trap-stars/lean">Lean</a> · <a href="booby-trap-stars/verify">code</a> · The two guarantees of the theorem in Lean 4; two exact programs sharing no code, every star with arcs of denominator up to 24</sub></p>
</td>
<td width="50%" valign="top">
<a href="patrol-equal-visits"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/patrol.svg" width="100%" alt="Equal visits are best"></a>
<p><b><a href="patrol-equal-visits">Equal visits are best</a></b><br>
A patroller visits a location m times per cycle; an attacker arrives at random and is caught at a constant rate while the patroller is present. Mellor, Glazebrook, Lin and Shone proved for two visits that equal search times and equal gaps are best, and conjectured it for every m. True for every m: the attacker's expected time is a quadratic form in the gaps whose kernel is a Green's function on a circle, which turns the problem into a sum of tanh terms, one per visit, maximised when the visits are equal.<br>
<sub><a href="patrol-equal-visits/paper">paper</a> · <a href="patrol-equal-visits/lean">Lean</a> · <a href="patrol-equal-visits/verify">code</a> · Theorem 1 in Lean 4, with the attacker model as definitions; two programs sharing no code, one exact on 227,800 patterns</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="prism-colourings-orientations"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/prism-colourings.svg" width="100%" alt="Colouring and orienting the prism"></a>
<p><b><a href="prism-colourings-orientations">Colouring and orienting the prism</a></b><br>
The prism Cₙ × K₂ has (q² − 3q + 3)ⁿ + (q − 1)(3 − q)ⁿ + (q − 1)(1 − q)ⁿ + q² − 3q + 1 proper colourings and 7ⁿ − 2·4ⁿ − 2ⁿ⁺¹ + 5 acyclic orientations, classical formulas from a recurrence. Stanley asks for direct proofs. Here are both: an orientation is acyclic exactly when it has no directed square and no winding cycle, counted through rings and blocks; colourings by inclusion-exclusion at each gap.<br>
<sub><a href="prism-colourings-orientations/paper">paper</a> · <a href="prism-colourings-orientations/lean">Lean</a> · <a href="prism-colourings-orientations/verify">code</a> · The whole note in Lean 4; two programs sharing no code, all orientations to n = 7</sub></p>
</td>
<td width="50%" valign="top">
<a href="factorial-tree-digraphs"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/factorial-tree.svg" width="100%" alt="The factorial tree and digraphs of paths and cycles"></a>
<p><b><a href="factorial-tree-digraphs">The factorial tree and digraphs of paths and cycles</a></b><br>
In the factorial tree each child adds q times an ancestor's label to its parent's. Stanley's exercise: the labels at height n sum to the digraphs on n vertices made of paths and cycles, q per path, and he asks for a direct proof. Here is a bijection: read each label as walks down the tree, and each jump starts a path; the cycles come along too.<br>
<sub><a href="factorial-tree-digraphs/paper">paper</a> · <a href="factorial-tree-digraphs/lean">Lean</a> · <a href="factorial-tree-digraphs/verify">code</a> · The whole proof in Lean 4; two programs sharing no code, every object to n = 8</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="q-catalan-eventual-unimodality"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/q-catalan.svg" width="100%" alt="The Carlitz–Riordan q-Catalan coefficients are eventually unimodal"></a>
<p><b><a href="q-catalan-eventual-unimodality">The Carlitz–Riordan q-Catalan coefficients are eventually unimodal</a></b><br>
Count Dyck paths of semilength n by the area under them. Winston and Kleitman (1983) and Stanton (1990) conjectured that every such row rises and then falls. Proved for all large n: six area ranges, each read through a tilted law (double counting, a saddle point, Airy asymptotics, a local limit theorem, a three-lines argument, an injection), all driven by one uniform bound on the characteristic function of the area. The threshold has no effective bound, so 400 < n < n₀ stays open.<br>
<sub><a href="q-catalan-eventual-unimodality/paper">paper</a> · <a href="q-catalan-eventual-unimodality/lean">Lean</a> · <a href="q-catalan-eventual-unimodality/verify">code</a> · The characteristic-function bound and the large-area lemmas in Lean 4; exact rows to n = 400 by two programs sharing no code</sub></p>
</td>
<td width="50%" valign="top">
<a href="slit-plane-catalan"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/slit-plane-catalan.svg" width="100%" alt="Catalan numbers on the slit plane"></a>
<p><b><a href="slit-plane-catalan">Catalan numbers on the slit plane</a></b><br>
Walks on the square lattice that never return to the half-line left of the origin are counted by Catalan numbers: 4ⁿCₙ of length 2n + 1 end at (0, 1). Stanley asks for combinatorial proofs of these formulas. Here are six: cut each walk at the axis, sort the pieces into cycles, and match loops with signed pairs of Dyck paths by a sign-reversing involution.<br>
<sub><a href="slit-plane-catalan/paper">paper</a> · <a href="slit-plane-catalan/lean">Lean</a> · <a href="slit-plane-catalan/verify">code</a> · The whole note in Lean 4, Shapiro's identity included; two programs sharing no code</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="wilf-identity-involutions"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/wilf.svg" width="100%" alt="A direct proof of Wilf's identity for permutations without long increasing subsequences"></a>
<p><b><a href="wilf-identity-involutions">A direct proof of Wilf's identity for permutations without long increasing subsequences</a></b><br>
For even k, Wilf proved in 1992 that C(2n, n) times the permutations of n with no increasing subsequence longer than k equals an alternating sum of products of involution counts, using Bessel determinants, and asked for a combinatorial proof. Here is one: the involutions become two teams of walkers beside a wall, the singly occupied sites trace closed curves, and a parity rule makes every wall bounce on one curve the same colour, so swapping colours along a curve pairs off all the negative terms.<br>
<sub><a href="wilf-identity-involutions/paper">paper</a> · <a href="wilf-identity-involutions/lean">Lean</a> · <a href="wilf-identity-involutions/verify">code</a> · The whole argument in Lean 4, Robinson–Schensted included; every history to k = 8, n = 5 checked, and an independent check sharing no code</sub></p>
</td>
<td width="50%" valign="top">
<a href="long-cycle-commutators"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/long-cycle-commutators.svg" width="100%" alt="A combinatorial count of the commutators equal to a long cycle"></a>
<p><b><a href="long-cycle-commutators">A combinatorial count of the commutators equal to a long cycle</a></b><br>
For odd n, the cycle (1 2 … n) is a commutator u v u⁻¹ v⁻¹ in exactly 2n·n!/(n+1) ways. The classical proof uses characters; Stanley's Bijective Proof Problem 84 asks for a combinatorial one. Here it is: from the Goupil–Schaeffer formula for unicellular maps, sign-reversing involutions cancel the count down to marked words, and a flagged telescope finishes it.<br>
<sub><a href="long-cycle-commutators/paper">paper</a> · <a href="long-cycle-commutators/lean">Lean</a> · <a href="long-cycle-commutators/verify">code</a> · The whole argument after the cited Goupil–Schaeffer formula in Lean 4, and the count itself proved in Lean with no hypothesis (by the classical character route); two programs sharing no code, to n = 9</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="description-tree-refinement"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/description-trees.svg" width="100%" alt="The description-tree refinement of the Gross–Witten–Wadia numerators"></a>
<p><b><a href="description-tree-refinement">The description-tree refinement of the Gross–Witten–Wadia numerators</a></b><br>
A lattice gauge theory expansion produces integer rows 1; 2, −2; 5, −14, 5; … whose sizes add up to the number of rooted bridgeless cubic maps. Voloshyn conjectured that each row counts Cori and Schaeffer's description trees by leaves plus maximal labels. Proved for every row: keep the root label as a catalytic variable, solve by the quadratic method, and match a hypergeometric differential equation.<br>
<sub><a href="description-tree-refinement/paper">paper</a> · <a href="description-tree-refinement/lean">Lean</a> · <a href="description-tree-refinement/verify">code</a> · Recurrence, uniqueness, Lemma 2 and the quartic identity in Lean 4; exact SymPy certificates; brute force and an independent recheck</sub></p>
</td>
<td width="50%" valign="top">
<a href="nonnested-matchings"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/nonnested.svg" width="100%" alt="Non-nested matchings in ordered graphs"></a>
<p><b><a href="nonnested-matchings">Non-nested matchings in ordered graphs</a></b><br>
Draw arcs between points on a line. How many can you draw with no k disjoint arcs, none inside another? Barát, Freschi and Tóth conjectured (k − 1)n; it fails from k = 5. Proved for k = 3 (2n, in both forms) and for k = 4 (3n) via the star polygons of 2- and 3-triangulations, and the strong form disproved for k = 4 by a 9-vertex graph: the conjecture is now decided for every k.<br>
<sub><a href="nonnested-matchings/paper">paper</a> · <a href="nonnested-matchings/lean">Lean</a> · <a href="nonnested-matchings/verify">code</a> · Theorems 1 and 2 and the star lemmas of Theorem 3 in Lean 4 (Capoyleas–Pach and Pilaud–Santos as stated hypotheses); every computation by two programs sharing no code</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="mahonian-superdiagonals"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/mahonian.svg" width="100%" alt="The superdiagonals of the Mahonian triangle"></a>
<p><b><a href="mahonian-superdiagonals">The superdiagonals of the Mahonian triangle</a></b><br>
Count permutations of n with n + i inversions and collect them as n varies. Claesson, Franklín and Steingrímsson conjectured that these superdiagonals are the main diagonal divided by a power of xC(x), up to a rational correction Pᵢ/(1 − x)^i of degree 3i − 2. Proved, with Pᵢ explicit: a three-term recurrence across the diagonals, pinned down by the subdiagonals, plus the first two-part partition (n+1)+(n+1), which gives the leading term.<br>
<sub><a href="mahonian-superdiagonals/paper">paper</a> · <a href="mahonian-superdiagonals/lean">Lean</a> · <a href="mahonian-superdiagonals/verify">code</a> · Fully formalised in Lean 4: the identity, the explicit Pᵢ and its degree, no hypotheses; P₁ to P₄ checked against the published values</sub></p>
</td>
<td width="50%" valign="top">
<a href="simmons-left-loaded"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/simmons-left-loaded.svg" width="100%" alt="Binomial distributions with integer mean are left-loaded"></a>
<p><b><a href="simmons-left-loaded">Binomial distributions with integer mean are left-loaded</a></b><br>
Compare the two tails of Bin(n, m/n) at each distance i from the mean: the lower tail wins near the mean and loses further out, yet for n > 2m every partial sum up to k = m stays positive, as Fokkink, Papavassiliou and Pelekis conjectured (first proved by Y. Zhang, November 2026). The trick is to keep summing past i = m, where the total is exactly zero.<br>
<sub><a href="simmons-left-loaded/paper">paper</a> · <a href="simmons-left-loaded/lean">Lean</a> · <a href="simmons-left-loaded/verify">code</a> · Binomial theorem in Lean 4; exact checks to n = 400 by two independent programs</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="renyi-ulam-two-lies"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/renyi-ulam-two-lies.svg" width="100%" alt="Even splitting in the Rényi–Ulam game: optimal with two lies, not with three or more"></a>
<p><b><a href="renyi-ulam-two-lies">Even splitting in the Rényi–Ulam game: optimal with two lies, not with three or more</a></b><br>
Find a hidden candidate with yes-or-no questions when up to two answers may be lies. Pálvölgyi conjectured in 2014 that, from a position where every class is even, asking about exactly half of each class is never beaten. True for two lies, by a congruence no other first question can avoid; false for three or more, where a congruence two questions deep makes halving cost one extra question.<br>
<sub><a href="renyi-ulam-two-lies/paper">paper</a> · <a href="renyi-ulam-two-lies/lean">Lean</a> · <a href="renyi-ulam-two-lies/verify">code</a> · Two-lie argument and three-lie obstruction in Lean 4; certificates checked by two independent programs</sub></p>
</td>
<td width="50%" valign="top">
<a href="frank-copula-inflation"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/frank-inflation.svg" width="100%" alt="Discretising a Frank copula can inflate correlation"></a>
<p><b><a href="frank-copula-inflation">Discretising a Frank copula can inflate correlation</a></b><br>
Cut a Frank-copula pair into ordinal categories and the scores can be more correlated than the latent pair: fifteen categories already give 0.8604 against Spearman's rho 0.8602, refuting Barbiero's attenuation conjecture, and it fails for every nonzero parameter.<br>
<sub><a href="frank-copula-inflation/paper">paper</a> · <a href="frank-copula-inflation/lean">Lean</a> · <a href="frank-copula-inflation/verify">code</a> · Closed-form regression, non-affinity and first variation in Lean 4; example certified by two interval-arithmetic programs</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="remoteness-three-branch-trees"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/remoteness.svg" width="100%" alt="Remoteness minimisers with three branch vertices"></a>
<p><b><a href="remoteness-three-branch-trees">Remoteness minimisers with three branch vertices</a></b><br>
Glue paths of lengths 53, 23, 21, 9, 9, 9 and six 1s into a tree with the smallest remoteness: every best tree has three branch vertices, refuting Conjecture 4.4 of Allie, du Preez, Hefty and Mafunda. The conjecture does hold for lengths (L, p, h, …, h).<br>
<sub><a href="remoteness-three-branch-trees/paper">paper</a> · <a href="remoteness-three-branch-trees/lean">Lean</a> · <a href="remoteness-three-branch-trees/verify">code</a> · Comparison with every starlike and two-branch tree in Lean 4; minimality by two independent programs</sub></p>
</td>
<td width="50%" valign="top">
<a href="biased-hitomezashi-loops"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/hitomezashi-biased.svg" width="100%" alt="Loop density of biased hitomezashi patterns"></a>
<p><b><a href="biased-hitomezashi-loops">Loop density of biased hitomezashi patterns</a></b><br>
Label every grid line 0 with probability p and stitch alternate segments. The expected number of closed loops per cell has a closed form for every p (Defant and Kravitz did p = 1/2); the fair coin is the unique minimum, and two different biases also have a closed form.<br>
<sub><a href="biased-hitomezashi-loops/paper">paper</a> · <a href="biased-hitomezashi-loops/lean">Lean</a> · <a href="biased-hitomezashi-loops/verify">code</a> · Label lemmas and series evaluation in Lean; remaining steps by paper proof and exact checks</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="magic-squares-genus-one"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/msos-genus1.svg" width="100%" alt="Genus-one curves on the magic-square-of-squares surface"></a>
<p><b><a href="magic-squares-genus-one">Genus-one curves on the magic-square-of-squares surface</a></b><br>
Magic squares of nine squares are rational points of the Auel-Singer surface in P⁸. Its only curves of geometric genus one and degree at most six are the sixteen known quartics where the centre entry vanishes; in degree seven, 110 of 8280 configurations remain open.<br>
<sub><a href="magic-squares-genus-one/paper">paper</a> · <a href="magic-squares-genus-one/verify">code</a> · Certified exclusions recomputed by independent code; no Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="fibonacci-cycle-eigenvalues"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/fibonacci-cycle.svg" width="100%" alt="Double eigenvalues of Fibonacci-weighted cycles"></a>
<p><b><a href="fibonacci-cycle-eigenvalues">Double eigenvalues of Fibonacci-weighted cycles</a></b><br>
Weight the edges of an n-cycle along the Fibonacci word. At n = 4F(k) exactly F(k) Laplacian eigenvalues are double, for any two positive weights a ≠ b (k ≥ 4); for weights 1 and 2 the eigenvalue 1 is double only at n = 20, 33, 53, 106. Foltz's conjecture, OEIS A401899.<br>
<sub><a href="fibonacci-cycle-eigenvalues/paper">paper</a> · <a href="fibonacci-cycle-eigenvalues/lean">Lean</a> · <a href="fibonacci-cycle-eigenvalues/verify">code</a> · Exact computation over Q[λ] with an independent recheck; transfer-matrix steps in Lean 4</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="moment-of-capture"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/finch-capture.svg" width="100%" alt="The moment of capture"></a>
<p><b><a href="moment-of-capture">The moment of capture</a></b><br>
In xₙ = xₙ₋₁ + xₙ₋ₖ² mod 3, the pre-period ends exactly six steps before the zero run that forces the 4-cycle, for every k ≥ 3; it fails for k = 2. Finch's Conjecture 23 (first proved by A. Shostka, November 2026).<br>
<sub><a href="moment-of-capture/paper">paper</a> · <a href="moment-of-capture/lean">Lean</a> · <a href="moment-of-capture/verify">code</a> · Lean 4 for k ≥ 6 and k = 2; k = 3 by computation</sub></p>
</td>
<td width="50%" valign="top">
<a href="spectre-twelve-fold"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/spectre.svg" width="100%" alt="A periodic twelve-fold tiling by the Spectre"></a>
<p><b><a href="spectre-twelve-fold">A periodic twelve-fold tiling by the Spectre</a></b><br>
The Spectre tiles the plane only non-periodically, but 54 rotated and translated copies, repeated by a lattice, cover almost every point exactly 12 times. Andrew Bayly's question.<br>
<sub><a href="spectre-twelve-fold/paper">paper</a> · <a href="spectre-twelve-fold/lean">Lean</a> · <a href="spectre-twelve-fold/verify">code</a> · Straight Spectre in Lean; curved Spectres by the same certificate</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="phyllotaxis-irregularity"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/phyllotaxis.svg" width="100%" alt="Irregularity versus growth rate in phyllotaxis"></a>
<p><b><a href="phyllotaxis-irregularity">Irregularity versus growth rate in phyllotaxis</a></b><br>
In disk-stacking phyllotaxis, separate bounds on irregularity, notch angle and growth rate cannot guarantee a Fibonacci transition: near every hexagonal front, an explicit cone of perturbed fronts makes a pentagon on the very first disk.<br>
<sub><a href="phyllotaxis-irregularity/paper">paper</a> · <a href="phyllotaxis-irregularity/lean">Lean</a> · <a href="phyllotaxis-irregularity/verify">code</a> · First-order lemmas in Lean; first-disk theorem by hand</sub></p>
</td>
<td width="50%" valign="top">
<a href="steady-state-dichotomy"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/steady-states.svg" width="100%" alt="One determinant decides the steady states"></a>
<p><b><a href="steady-state-dichotomy">One determinant decides the steady states</a></b><br>
For three-species quadratic zero-one networks, the sign of one 3 × 3 determinant of rate constants separates an absorbing box with 1, 3 or 5 steady states from finite-time escape with 0, 2 or 4; four and five are attained.<br>
<sub><a href="steady-state-dichotomy/paper">paper</a> · <a href="steady-state-dichotomy/lean">Lean</a> · <a href="steady-state-dichotomy/verify">code</a> · Both extreme examples in Lean; dichotomy by hand</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="product-state-trajectories"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/product-state.svg" width="100%" alt="When a product state stays a product state"></a>
<p><b><a href="product-state-trajectories">When a product state stays a product state</a></b><br>
If a Hamiltonian keeps one product state a product state at all times, a constant local Hamiltonian generates the same trajectory, whatever the spectrum; constant entanglement alone is not enough. A Physics Stack Exchange question.<br>
<sub><a href="product-state-trajectories/paper">paper</a> · <a href="product-state-trajectories/lean">Lean</a> · <a href="product-state-trajectories/verify">code</a> · Core and Section 6 in Lean; final assembly by hand</sub></p>
</td>
<td width="50%" valign="top">
<a href="common-quartets"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/quartets.svg" width="100%" alt="Common quartets of three trees"></a>
<p><b><a href="common-quartets">Common quartets of three trees</a></b><br>
Any three phylogenetic trees on 14 species agree on some four-species subtree, and 13 is not enough; for k trees the threshold is between 2ᵏ + 2 and 2·3ᵏ⁻¹ + 1. Snir and Yuster's question.<br>
<sub><a href="common-quartets/paper">paper</a> · <a href="common-quartets/lean">Lean</a> · <a href="common-quartets/verify">code</a> · Bounds and examples in Lean; h(3) ≤ 14 by checked SAT proofs</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="critical-discs-cover"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/critical-discs-cover.svg" width="100%" alt="Critical random discs cover the disc"></a>
<p><b><a href="critical-discs-cover">Critical random discs cover the disc</a></b><br>
Discs of areas π, π/2, π/3, … with uniform centres cover the unit disc almost surely, assuming Zhou's new criterion for the interior; the rim follows from Shepp's theorem.<br>
<sub><a href="critical-discs-cover/paper">paper</a> · <a href="critical-discs-cover/lean">Lean</a> · <a href="critical-discs-cover/verify">code</a> · Conditional on Zhou; analytic core in Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="zeta-along-a-semicircle"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/zeta-along-a-semicircle.svg" width="100%" alt="Zeta along a semicircle"></a>
<p><b><a href="zeta-along-a-semicircle">Zeta along a semicircle</a></b><br>
|ζ(z)| rises strictly along the semicircle from the trivial zero −4 to 6, and along the one from −2; along the semicircles through −6, −8, …, −40 it dips. Computer assisted in ball arithmetic.<br>
<sub><a href="zeta-along-a-semicircle/paper">paper</a> · <a href="zeta-along-a-semicircle/lean">Lean</a> · <a href="zeta-along-a-semicircle/verify">code</a> · Computer assisted; reductions in Lean</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="every-path-count-but-three"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/every-path-count-but-three.svg" width="100%" alt="Every path count except three"></a>
<p><b><a href="every-path-count-but-three">Every path count except three</a></b><br>
The largest number of simple paths between two vertices of a graph can be every positive integer except 3: four families where a path can use only one added vertex give 2a, 6a + 1, 6a + 9, 6a + 11.<br>
<sub><a href="every-path-count-but-three/paper">paper</a> · <a href="every-path-count-but-three/lean">Lean</a> · <a href="every-path-count-but-three/verify">code</a> · Construction in Lean; 3 impossible by hand</sub></p>
</td>
<td width="50%" valign="top">
<a href="debruijn-cycles-two-short"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/debruijn-cycles-two-short.svg" width="100%" alt="De Bruijn cycles two short"></a>
<p><b><a href="debruijn-cycles-two-short">De Bruijn cycles two short</a></b><br>
B(n) has (2ⁿ − (−1)ⁿ)/3 · 2^(2ⁿ⁻¹ − 2n + 2) cycles of length 2ⁿ − 2, proving a 1972 count and correcting the formula printed in 1982: a rank-one Laplacian change, inverted exactly because the walk mixes in n − 1 steps.<br>
<sub><a href="debruijn-cycles-two-short/paper">paper</a> · <a href="debruijn-cycles-two-short/lean">Lean</a> · <a href="debruijn-cycles-two-short/verify">code</a> · Determinant algebra in Lean; BEST and matrix-tree cited</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="polygon-cells-are-small"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/polygon-cells-are-small.svg" width="100%" alt="The cells of a regular polygon are small"></a>
<p><b><a href="polygon-cells-are-small">The cells of a regular polygon are small</a></b><br>
Draw every diagonal of a regular n-gon with side 1: every cell has area at most C/n, except the odd central cell (area → π/16); the side triangles are usually not the largest.<br>
<sub><a href="polygon-cells-are-small/paper">paper</a> · <a href="polygon-cells-are-small/lean">Lean</a> · <a href="polygon-cells-are-small/verify">code</a> · Partial answer; arithmetic core in Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="strange-operator-twist"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/strange-operator-twist.svg" width="100%" alt="Bogner's strange operator carries a √2 twist"></a>
<p><b><a href="strange-operator-twist">Bogner's strange operator carries a √2 twist</a></b><br>
A Calabi-Yau operator with integral period and mirror map but fractional instanton numbers: read through a multicover formula twisted by √2, they become integers, as the cusp predicts; proved at each p ≥ 5 given a Frobenius structure.<br>
<sub><a href="strange-operator-twist/paper">paper</a> · <a href="strange-operator-twist/lean">Lean</a> · <a href="strange-operator-twist/verify">code</a> · Conditional theorem; elementary algebra in Lean</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="incomplete-open-solids"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/incomplete-open-solids.svg" width="100%" alt="Incomplete open solids by hand"></a>
<p><b><a href="incomplete-open-solids">Incomplete open solids by hand</a></b><br>
LeWitt's 122 incomplete open cubes counted with pencil and paper, and the same for the tetrahedron (6) and the octahedron (185): Burnside for many edges, spanning trees after deleting unused vertices for few.<br>
<sub><a href="incomplete-open-solids/paper">paper</a> · <a href="incomplete-open-solids/lean">Lean</a> · <a href="incomplete-open-solids/verify">code</a> · Finite counts in Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="four-acute-faces"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/four-acute-faces.svg" width="100%" alt="Four acute faces"></a>
<p><b><a href="four-acute-faces">Four acute faces</a></b><br>
Four random points on a sphere span a tetrahedron with four acute faces with probability exactly 1/12: flipping signs gives eight tetrahedra, and on average 2/3 of them succeed.<br>
<sub><a href="four-acute-faces/paper">paper</a> · <a href="four-acute-faces/lean">Lean</a> · <a href="four-acute-faces/verify">code</a> · In Lean, including the probability</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="every-other-residue"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/every-other-residue.svg" width="100%" alt="Every other residue"></a>
<p><b><a href="every-other-residue">Every other residue</a></b><br>
Two sets that each hit every residue mod 2^k once can be matched inside Z/2^(k+1) so that the sums are exactly the even or exactly the odd residues; a case of Snevily's even-order conjecture.<br>
<sub><a href="every-other-residue/paper">paper</a> · <a href="every-other-residue/lean">Lean</a> · <a href="every-other-residue/verify">code</a> · In Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="equal-perimeter-rectangles"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/equal-perimeter.svg" width="100%" alt="Equal perimeters, no two alike"></a>
<p><b><a href="equal-perimeter-rectangles">Equal perimeters, no two alike</a></b><br>
A square splits into nine rectangles of equal perimeter, no two congruent; nine is the fewest, with exactly five solutions.<br>
<sub><a href="equal-perimeter-rectangles/paper">paper</a> · <a href="equal-perimeter-rectangles/verify">code</a> · Exhaustive search, two independent programs</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="squared-rectangle-697x611"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/squaring.svg" width="100%" alt="697 × 611 in fourteen squares"></a>
<p><b><a href="squared-rectangle-697x611">697 × 611 in fourteen squares</a></b><br>
The rectangle needs exactly fourteen squares, not seventeen, so it is not a counterexample to the minimal squaring conjecture.<br>
<sub><a href="squared-rectangle-697x611/paper">paper</a> · <a href="squared-rectangle-697x611/verify">code</a> · Complete enumeration, checked against OEIS</sub></p>
</td>
<td width="50%" valign="top">
<a href="math-magic-problems"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/bishops.svg" width="100%" alt="Three armies of bishops"></a>
<p><b><a href="math-magic-problems">Three armies of bishops</a></b><br>
Three armies of five bishops fit on a 5 × 5 board and three of eight on 6 × 6, and no more: Friedman's two values.<br>
<sub><a href="math-magic-problems/paper">paper</a> · <a href="math-magic-problems/verify">code</a> · Exhaustive count of diagonal labellings</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="math-magic-problems"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/capture.svg" width="100%" alt="Chess capture patterns"></a>
<p><b><a href="math-magic-problems">Chess capture patterns</a></b><br>
Friedman's capture digraphs q, r and s are not made by any chess position, on any board.<br>
<sub><a href="math-magic-problems/paper">paper</a> · <a href="math-magic-problems/verify">code</a> · Two independent solvers</sub></p>
</td>
<td width="50%" valign="top">
<a href="math-magic-problems"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/kings.svg" width="100%" alt="Kings that touch in a cycle"></a>
<p><b><a href="math-magic-problems">Kings that touch in a cycle</a></b><br>
Kings with touch counts (1,3,6), (1,6,3) or (2,3,4) admit no finite arrangement: Friedman's unsolved problem 24.<br>
<sub><a href="math-magic-problems/paper">paper</a> · <a href="math-magic-problems/verify">code</a> · DRUP certificates, independent Z3 check</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="math-magic-problems"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/heptomino.svg" width="100%" alt="A heptomino that never balances"></a>
<p><b><a href="math-magic-problems">A heptomino that never balances</a></b><br>
This heptomino never fills a square with equal row and column counts, in any size: one shape of Friedman's problem 15.<br>
<sub><a href="math-magic-problems/paper">paper</a> · <a href="math-magic-problems/verify">code</a> · Proof by hand, exact checker</sub></p>
</td>
<td width="50%" valign="top">
<a href="math-magic-problems"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/tournament.svg" width="100%" alt="A tournament schedule that beats the table"></a>
<p><b><a href="math-magic-problems">A tournament schedule that beats the table</a></b><br>
Friedman's optimal tournaments: exact best schedules over all adaptive plans, two of them better than the published values.<br>
<sub><a href="math-magic-problems/paper">paper</a> · <a href="math-magic-problems/verify">code</a> · Exact recursion, two programs</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="math-magic-problems"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/prime-signature.svg" width="100%" alt="A misfiled prime signature"></a>
<p><b><a href="math-magic-problems">A misfiled prime signature</a></b><br>
In Friedman's prime-signature table, 1022303⁴ belongs in cell (4, 411), where it is the smallest; cell (4, 41) is empty.<br>
<sub><a href="math-magic-problems/paper">paper</a> · <a href="math-magic-problems/verify">code</a> · Proof by hand, computer search</sub></p>
</td>
<td width="50%" valign="top">
<a href="powers-of-four-representations"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/powers-of-four.svg" width="100%" alt="Deleting the powers of four"></a>
<p><b><a href="powers-of-four-representations">Deleting the powers of four</a></b><br>
Remove 16, 64, 256, … and the ordered ways to write n as a sum of three survivors still rise at every n: Sándor and Yang's Remark 1.3.<br>
<sub><a href="powers-of-four-representations/paper">paper</a> · <a href="powers-of-four-representations/lean">Lean</a> · <a href="powers-of-four-representations/verify">code</a> · Proposition 1 in Lean; Problem 1.4 facts by hand</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="tangent-circles-incentre"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/tangent-circles.svg" width="100%" alt="Three circles and a fair coin"></a>
<p><b><a href="tangent-circles-incentre">Three circles and a fair coin</a></b><br>
A triangle through random points on three touching circles contains the incentre with probability exactly 1/2, for all radii.<br>
<sub><a href="tangent-circles-incentre/paper">paper</a> · <a href="tangent-circles-incentre/lean">Lean</a> · <a href="tangent-circles-incentre/verify">code</a> · Partly in Lean; geometry by hand</sub></p>
</td>
<td width="50%" valign="top">
<a href="zero-sum-selection-game"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/zero-sum.svg" width="100%" alt="A zero-sum selection game"></a>
<p><b><a href="zero-sum-selection-game">A zero-sum selection game</a></b><br>
Lev's question: the winning matrices form a union of subspaces of dimension n(n+1)/2 − 1, and recognising them is Π₂ᵖ-complete.<br>
<sub><a href="zero-sum-selection-game/paper">paper</a> · <a href="zero-sum-selection-game/lean">Lean</a> · <a href="zero-sum-selection-game/verify">code</a> · Partly in Lean; reduction by hand</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="inverse-pairs-five"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/inverse-pairs.svg" width="100%" alt="Five from inverse pairs"></a>
<p><b><a href="inverse-pairs-five">Five from inverse pairs</a></b><br>
Summing 1/√(a·ā) over a and its inverse mod p gives 5 + O(p^(−1/8+ε)): the inverse pairs behave like all pairs, and those sum to (∑ 1/√a)²/p → 4.<br>
<sub><a href="inverse-pairs-five/paper">paper</a> · <a href="inverse-pairs-five/lean">Lean</a> · <a href="inverse-pairs-five/verify">code</a> · In Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="easiest-dice"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/easiest-dice.svg" width="100%" alt="The easiest dice to tell apart"></a>
<p><b><a href="easiest-dice">The easiest dice to tell apart</a></b><br>
Among loaded dice whose faces are capped at probability r, a staircase against its own reversal is the easiest pair to tell apart, for any number of faces and rolls; this answers an open Math.SE question with its equality cases.<br>
<sub><a href="easiest-dice/paper">paper</a> · <a href="easiest-dice/lean">Lean</a> · <a href="easiest-dice/verify">code</a> · In Lean; equality cases for two rolls partly open</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="tanh-product-integral"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/tanh-product.svg" width="100%" alt="An integral of hyperbolic tangents"></a>
<p><b><a href="tanh-product-integral">An integral of hyperbolic tangents</a></b><br>
The integral of tanh(x)tanh(2x)⋯tanh(nx)/x² reduces, for odd n, to logarithms and L′(−1) values with explicit coefficients; a cotangent symmetry explains which conductors appear, answering an open Math.SE question.<br>
<sub><a href="tanh-product-integral/paper">paper</a> · <a href="tanh-product-integral/lean">Lean</a> · <a href="tanh-product-integral/verify">code</a> · Residue steps in Lean; analytic steps cited</sub></p>
</td>
<td width="50%"></td>
</tr>
</table>

### Partial progress

Part of the question answered; the rest is still open.

<table>
<tr>
<td width="50%" valign="top">
<a href="cube-unfoldings-almost-all"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/cube-unfoldings-almost-all.svg" width="100%" alt="Almost every unfolding of the high-dimensional cube tiles space"></a>
<p><b><a href="cube-unfoldings-almost-all">Almost every unfolding of the high-dimensional cube tiles space</a></b><br>
Cut the boundary of the d-dimensional cube along ridges and unfold it: the ordinary cube has 11 such nets, and each tiles the plane. O'Rourke asked in 2021 whether every unfolding tiles, for every d. As d grows, the proportion of unfoldings that do, together with their point reflections, tends to one. The proof numbers the cells so that each pair of opposite numbers is hit exactly once. Whether every unfolding tiles stays open.<br>
<sub><a href="cube-unfoldings-almost-all/paper">paper</a> · <a href="cube-unfoldings-almost-all/lean">Lean</a> · <a href="cube-unfoldings-almost-all/verify">code</a> · Theorems in Lean, shapes counted up to cube symmetry</sub></p>
</td>
<td width="50%" valign="top">
<a href="saari-all-but-one-collinear"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/saari-all-but-one-collinear.svg" width="100%" alt="Saari's conjecture when all bodies but one stay on a moving line"></a>
<p><b><a href="saari-all-but-one-collinear">Saari's conjecture when all bodies but one stay on a moving line</a></b><br>
Saari conjectured in 1970 that bodies moving under gravity with constant moment of inertia turn as a rigid body. This holds for five or more bodies in the plane, with any masses, when all but one of them stay on a common line that may move freely. The last body must then lie on the line too. If it meets the line at some time, imaginary time gives the proof, which is formalised in Lean; if it never does, the proof is by hand. The general conjecture stays open.<br>
<sub><a href="saari-all-but-one-collinear/paper">paper</a> · <a href="saari-all-but-one-collinear/lean">Lean</a> · <a href="saari-all-but-one-collinear/verify">code</a> · One case in Lean, the rest by hand</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="six-body-finiteness"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/six-body-finiteness.svg" width="100%" alt="Finitely many central configurations for six bodies with comparable masses"></a>
<p><b><a href="six-body-finiteness">Finitely many central configurations for six bodies with comparable masses</a></b><br>
In a central configuration each body is pulled to the centre of mass with a force proportional to its distance. Smale's sixth problem asks whether given masses always have only finitely many such shapes, up to similarity. Six bodies do when the largest mass is at most four times the smallest, more generally when 1/√a + 1/√b ≥ 1/√c for the two largest masses a, b and the smallest c, and when five masses are equal. The question for all six-body masses stays open.<br>
<sub><a href="six-body-finiteness/paper">paper</a> · <a href="six-body-finiteness/verify">code</a> · Proof by hand, not formalised</sub></p>
</td>
<td width="50%" valign="top">
<a href="genus-unimodality"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/genus-unimodality.svg" width="100%" alt="Unimodal genus distributions for products of cubic outerplanar graphs and for planar graphs of bounded degree"></a>
<p><b><a href="genus-unimodality">Unimodal genus distributions for products of cubic outerplanar graphs and for planar graphs of bounded degree</a></b><br>
Count the rotation systems of a graph by the genus of the surface they embed it in. Gross, Robbins and Tucker conjectured the counts are log-concave; Mohar disproved that and conjectured they are always unimodal. For cubic outerplanar graphs Chen and Yang reduced the question to the matching number of a random edge subset of a tree, where log-concavity fails. Unimodality holds for every finite product of the tree polynomials of diameter at most four, through a coefficient test whose products are always unimodal; for every forest with expected matching deficit at most 1/2 or above an absolute constant, so for all but an exponentially small proportion of 2-connected cubic outerplanar multigraphs; and for large simple planar graphs of bounded degree, 2-connected and 3-edge-connected, with small cuts, including bounded treewidth. The general conjecture stays open.<br>
<sub><a href="genus-unimodality/paper">paper</a> · <a href="genus-unimodality/verify">code</a> · Proofs on paper, refereed by a second model with a fix check; Proposition 11 by two exact certificates sharing no code; the product lemma, branch formula and rank formula checked by separate programs; 11 planted errors rejected; no Lean</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="random-stable-polynomials"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/random-stable-polynomials.svg" width="100%" alt="The probability that a Gaussian random polynomial is Hurwitz or Schur stable"></a>
<p><b><a href="random-stable-polynomials">The probability that a Gaussian random polynomial is Hurwitz or Schur stable</a></b><br>
Give a polynomial of degree n independent standard normal coefficients. Gasull asked (Problem 21, 2021) how fast the probability p_n that all its roots lie in the left half-plane, and the probability q_n that they lie in the unit disc, tend to zero, and whether both strictly decrease. For the half-plane, monotonicity is settled: p_n &lt; √(n/2^(n−1)) p_(n−1), so p_n strictly decreases, and p_n ~ C·2^(−n(n+1)/2)(πn)^(n/4); the full asymptotic expansion Gasull asked for is not given. For the disc, q_n = ρ^(n+o(n)) with 1/2 ≤ ρ ≤ 0.6586, q_1 &gt; … &gt; q_21 by a certified computation, and q_n decreases on a set of degrees of lower density greater than 7/12; strict decrease for every n stays open. The tool is the Schur–Cohn recursion carried over to the half-plane.<br>
<sub><a href="random-stable-polynomials/paper">paper</a> · <a href="random-stable-polynomials/lean">Lean</a> · <a href="random-stable-polynomials/verify">code</a> · Proofs on paper, refereed by a second model with a fix check; in Lean 4: the two stability recursions, the Schur–Cohn determinant, the rate constants and the density argument of the adjacent-ratio theorem (20 mutants rejected); q_1 to q_8 by a certified computation and q_1 &gt; … &gt; q_21 by integer and rational certificates, each with an independent recheck sharing no code; 9 + 4 planted errors in the programs rejected</sub></p>
</td>
<td width="50%" valign="top">
<a href="n-times-sigma"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/n-times-sigma.svg" width="100%" alt="Primitive solutions of m σ(m) = n σ(n): counting and small supports"></a>
<p><b><a href="n-times-sigma">Primitive solutions of m σ(m) = n σ(n): counting and small supports</a></b><br>
12 σ(12) = 14 σ(14) = 336. Multiplying both entries by a coprime number gives more solutions, so Moser asked (Guy, Unsolved Problems in Number Theory, B11) whether there are infinitely many primitive ones, and Guy asked whether m/n is bounded. Both stay open. There are at most N^(4/17+o(1)) primitive solutions up to N, against Pollack and Pomerance's N^(1/2+o(1)) for friendly pairs, and the number of solutions with first entry at most X is κX + O(X^(4/17+ε)), the asymptotic Guy credits to Erdős, whose 1959 paper treats a different equation. Infinitely many primitive solutions exist exactly when the mean square of the error tends to infinity. No solution lives on two primes, and one family of three-prime shapes allows only the conditional Mersenne pairs.<br>
<sub><a href="n-times-sigma/paper">paper</a> · <a href="n-times-sigma/lean">Lean</a> · <a href="n-times-sigma/verify">code</a> · Counting theorems on paper, refereed by a second model with a fix check; in Lean 4: most of the small-support results (47 mutants rejected); computations to 1.5 million and a record pair of ratio 2.3623 by two programs with no shared code; 10 planted errors in the programs rejected</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="saw-three-crossing-seams"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/saw-three-crossing-seams.svg" width="100%" alt="A lower bound for the square-lattice connective constant"></a>
<p><b><a href="saw-three-crossing-seams">A lower bound for the square-lattice connective constant</a></b><br>
Let cₙ count the n-step self-avoiding walks on the square lattice; their growth rate μ = lim cₙ^(1/n) is known only numerically, about 2.638159. The best refereed lower bound was 2.625622 (Jensen 2004). Now μ &gt; 2^64/7006564951765643774 &gt; 2.63278. Kesten's irreducible-bridge renewal is pushed past the widths that can be counted directly: a long bridge is cut at a uniquely chosen chain of seams, cuts crossed by exactly three edges, and the seam-to-seam weights form a positive operator on 2304 states. One positive integer vector then certifies the bound, with no spectral assumption. The bound is recorded in Tao's list of optimization constants (38a).<br>
<sub><a href="saw-three-crossing-seams/proof.md">proof</a> · <a href="saw-three-crossing-seams/lean">Lean</a> · Lean 4: every step, conditional only on the raw interval outputs of the two strip programs; certificate reproduced by an independent uncached replay, an independent recomputation and a third-party replay; 10 planted errors in Lean rejected</sub></p>
</td>
<td width="50%" valign="top">
<a href="self-packing-digraphs"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/self-packing.svg" width="100%" alt="Every digraph of large order n with at most 2n−4 arcs packs with itself"></a>
<p><b><a href="self-packing-digraphs">Every digraph of large order n with at most 2n−4 arcs packs with itself</a></b><br>
A digraph packs with itself if some permutation of its vertices carries no arc onto an arc. Żak conjectured, crediting Benhocine and Wojda, that at most 2n−4 arcs always suffice, and the question was asked on MathOverflow in 2017; for every n ≥ 4 an example with 2n−3 arcs does not pack. This holds for every n ≥ 2^(20·10^2100), and an exhaustive computation confirms it for 4 ≤ n ≤ 9. A uniformly random permutation fails only at high-degree vertices: send each hub to a carefully chosen low-degree vertex, place the few vertices this constrains, and finish with the lopsided local lemma for random bijections. The hard digraphs are near-stars, where one vertex sees almost every other in one direction, and there the budget of 2n−4 arcs is counted exactly. The orders 10 ≤ n < 2^(20·10^2100) stay open.<br>
<sub><a href="self-packing-digraphs/paper">paper</a> · <a href="self-packing-digraphs/verify">code</a> · Theorem 1 on paper, checked by hand and by two referee reviews; census for n ≤ 9 by two programs with no shared code; 16 planted errors rejected</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="rational-shears"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/rational-shears.svg" width="100%" alt="Rational shears that do not generate free semigroups"></a>
<p><b><a href="rational-shears">Rational shears that do not generate free semigroups</a></b><br>
Take the shears A = [[1, λ], [0, 1]] and B = [[1, 0], [λ, 1]]. Guyot asked whether some rational λ strictly between −1 and 1, other than 0, makes the semigroup they generate free, and Brenner and Charnow asked in 1978 about λ = 3/n. It is not free at 3/q for every q > 3 prime to 3, and, with checked certificates, not free whenever the numerator of λ is at most 8. A word whose product equals that of its reversal gives a relation; with four runs this is one equation in four exponents, and for λ = p/q a divisor d > 1 of q² − 1 with d ≡ 1 modulo p² solves it, which covers almost every denominator. Short relations do not always exist: at (q − 1)/q with q ≥ 7 prime, no two distinct words of at most four runs are equal. Guyot's question stays open.<br>
<sub><a href="rational-shears/paper">paper</a> · <a href="rational-shears/lean">Lean</a> · <a href="rational-shears/verify">code</a> · Lean 4 for Theorems A and D and the divisor criteria, standard axioms, 18 planted errors rejected; certificates for numerators up to 8 checked by two independent programs; the density theorem on paper; refereed by a second model</sub></p>
</td>
<td width="50%" valign="top">
<a href="cubic-domatic-girth-336"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/domatic336.svg" width="100%" alt="Cubic bipartite graphs of girth at least 336 split into three dominating sets"></a>
<p><b><a href="cubic-domatic-girth-336">Cubic bipartite graphs of girth at least 336 split into three dominating sets</a></b><br>
Kostochka asked whether every cubic bipartite graph splits into three dominating sets, and Henning posed it as a conjecture. It holds at girth at least 336, and for every cubic graph with a perfect matching at girth at least 337. Remove the matching, colour each cycle periodically from a random phase per slot, and recolour one of two random candidate windows per slot from the matching partners; the unchosen window offers its colours to other slots. The chance that a window cannot be completed is computed exactly by a dynamic programme, and the Lovász local lemma, with at most 29,242 dependencies per event, finishes.<br>
<sub><a href="cubic-domatic-girth-336/paper">paper</a> · <a href="cubic-domatic-girth-336/lean">Lean</a> · <a href="cubic-domatic-girth-336/verify">code</a> · Whole proof in Lean 4, including the exact computation checked by the kernel; 15 mutation tests; an independent exact recheck</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="genus-graph-arrangements"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/genus-bundles.svg" width="100%" alt="A sharp genus bound for pairwise intersecting graph arrangements"></a>
<p><b><a href="genus-graph-arrangements">A sharp genus bound for pairwise intersecting graph arrangements</a></b><br>
Cover a graph with fixed rotations by connected pieces, any two of which meet. If the graph needs genus at least h, some 4h of the pieces already do, and 4h is sharp even for arcs crossing pairwise once. Colin de Verdière, Medina, Roldán-Pensado and Salazar proved 4g + 5 when one piece meets all the others; here no such piece is needed. The proof localizes alternating forms on the cycle space, and prescribed thrackle crossing data turn out to be realizable on the sphere exactly when every four edges are.<br>
<sub><a href="genus-graph-arrangements/paper">paper</a> · <a href="genus-graph-arrangements/lean">Lean</a> · <a href="genus-graph-arrangements/verify">code</a> · In Lean 4 in the finite rotation model (the sharp test and the single-crossing construction); the topological reading is on paper; 7 mutation tests</sub></p>
</td>
<td width="50%" valign="top">
<a href="fokkink-rendezvous-k4"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/rendezvous-k4.svg" width="100%" alt="Tighter bounds for symmetric rendezvous on four locations"></a>
<p><b><a href="fokkink-rendezvous-k4">Tighter bounds for symmetric rendezvous on four locations</a></b><br>
Two players each visit one of four places a day by the same random rule, with no common names for the places; M4 is the least expected meeting day, open since Anderson and Weber. Du proved 3.520020 ≤ M4 < 3.562128. Now 3.5211299 ≤ M4 < 3.5569284: a failed round of waiting or touring tells both players they chose alike, so they can switch rules together, and a refined certificate lifts the lower end. Any certificate of Du's form on his tree stops at 3.5543206.<br>
<sub><a href="fokkink-rendezvous-k4/paper">paper</a> · <a href="fokkink-rendezvous-k4/verify">code</a> · Every bound checked twice in exact arithmetic by programs sharing no code; 8 mutation tests</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="box-search-quadratic-support"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/box-search.svg" width="100%" alt="Optimal Searcher strategies of quadratic support for two hidden objects among boxes with two search times"></a>
<p><b><a href="box-search-quadratic-support">Optimal Searcher strategies of quadratic support for two hidden objects among boxes with two search times</a></b><br>
In Lidbetter's box search game a Hider puts two objects in n boxes and the Searcher pays the time until both are found. Lidbetter's optimal Searcher mixes C(n, 2)(n − 2)! orders, and he asked for one using only O(n²). With two search times, each on m boxes: when m is a prime power, one random affine map labels both classes and a weighted mix of two couplings is optimal with at most 6m(m − 1) orders; when 2m + 1 is prime, folded multiplier maps give at most n², via a footrule identity of Wang, Xiao and Xu; explicit mixes also cover m = 10 and 12.<br>
<sub><a href="box-search-quadratic-support/paper">paper</a> · <a href="box-search-quadratic-support/lean">Lean</a> · <a href="box-search-quadratic-support/verify">code</a> · Both theorems in Lean 4, from the definition of the game; 20 mutation tests; an independent exact checker sharing no code</sub></p>
</td>
<td width="50%" valign="top">
<a href="ruckle-accumulation-games"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/ruckle.svg" width="100%" alt="Ruckle's accumulation game conjecture holds when n − k ≤ 6"></a>
<p><b><a href="ruckle-accumulation-games">Ruckle's accumulation game conjecture holds when n − k ≤ 6</a></b><br>
A hider spreads material over n locations and a searcher removes r of them; the hider wins if the k = n − r left hold at least one unit. Kikuta and Ruckle conjectured in 2002 that some uniform spread is always optimal, and Leong, Dimakis and Ho conjectured the same for symmetric storage allocations. It holds whenever at most six locations are removed: the Manickam–Miklós–Singhi inequality covers large n, and every step of the finite band below is closed by a classical argument or a branch-and-bound certificate.<br>
<sub><a href="ruckle-accumulation-games/paper">paper</a> · <a href="ruckle-accumulation-games/verify">code</a> · Computer-assisted, no Lean: 74 certificates, each accepted in exact arithmetic by two checkers sharing no code; 36 corrupted certificates rejected</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="sun-5k-irreducibility"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/sun-5k-irreducibility.svg" width="100%" alt="Sun's conjecture for (5k)!/k!⁵: irreducible up to one million, no factor of degree at most 17"></a>
<p><b><a href="sun-5k-irreducibility">Sun's conjecture for (5k)!/k!⁵: irreducible up to one million, no factor of degree at most 17</a></b><br>
In 2013 Zhi-Wei Sun conjectured that the partial sums of Σ (mk)!/k!^m xᵏ are irreducible over Q for every m ≥ 2; Wei proved m = 2 in 2026. For m = 5 three partial results hold. P_N is irreducible for every N ≤ 10⁶, and for every N it has no factor of degree at most 17: modulo a prime p, Lucas's theorem makes P_N a product of powers of two fixed polynomials, every root lies just outside |x| = 1/3125, which bounds the leading coefficient of a factor, and the primes at which a degree fails must all divide it. The 5-adic and 2-adic Newton polygons follow the digits of N, so the degree of any factor obeys digit rules, and P_N is irreducible for N = 2^r, 5^r and 2·5^r. A split into two factors of degree at least 18 remains open.<br>
<sub><a href="sun-5k-irreducibility/paper">paper</a> · <a href="sun-5k-irreducibility/verify">code</a> · No Lean; computer-assisted with exact integer arithmetic: degrees 1 to 17 by two programs sharing no code, N ≤ 140,236 rechecked independently, 140,237 ≤ N ≤ 10⁶ by one program; refereed by a second model</sub></p>
</td>
<td width="50%" valign="top">
<a href="casas-alvero-degree-twenty"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/casas-alvero-degree-twenty.svg" width="100%" alt="Casas-Alvero in degree 20: every root has multiplicity at most 6"></a>
<p><b><a href="casas-alvero-degree-twenty">Casas-Alvero in degree 20: every root has multiplicity at most 6</a></b><br>
Casas-Alvero conjectured in 2001 that a complex polynomial of degree d sharing a root with each of its first d − 1 derivatives is a power of a linear polynomial. It is known for prime powers, twice prime powers and a few more degrees, and 20 is the smallest open one; Massri showed a root of a counterexample there has multiplicity at most 10. It has at most 6. Reductions at 2, 5, 17 and 19 leave a finite case analysis, computed twice by programs sharing no code and mutation-tested. Along the way: M ≤ d − GQ for every prime power Q exactly dividing d, with an explicit G, and M ≤ d/2 in the degrees 8pᵃ outside fourteen primes.<br>
<sub><a href="casas-alvero-degree-twenty/paper">paper</a> · <a href="casas-alvero-degree-twenty/verify">code</a> · No Lean; computer-assisted, 26 Checks each computed by two implementations sharing no code, 36 planted errors all rejected; refereed</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="tuza-independent-transversal"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/tuza-independent-transversal.svg" width="100%" alt="Tuza's conjecture when an independent set meets every triangle"></a>
<p><b><a href="tuza-independent-transversal">Tuza's conjecture when an independent set meets every triangle</a></b><br>
Tuza conjectured that the edges meeting all triangles of a graph can be chosen at most twice as numerous as a largest family of edge-disjoint triangles. When an independent set S meets every triangle, the rest of the graph is triangle-free and packing and covering become a list edge-colouring problem, each vertex listing its neighbours in S. The conjecture holds when every vertex has at most four neighbours in S, so whenever |S| ≤ 4, with no condition on the triangle-free part; recolouring fans and a parity argument carry the proof. A topological criterion through matching complexes, a refinement that handles the 13-vertex cubic-residue circulant, and a peeling rule for neighbourhoods overlapping along a forest extend it.<br>
<sub><a href="tuza-independent-transversal/paper">paper</a> · <a href="tuza-independent-transversal/lean">Lean</a> · <a href="tuza-independent-transversal/verify">code</a> · Theorem 1.1 and Corollary 1.2 in Lean 4, no hypotheses (Theorems 1.4, 1.5 and 4.8 not formalised); independent programs for every stated finite fact</sub></p>
</td>
<td width="50%" valign="top">
<a href="inscribed-rectangles-distorted-spirals"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/inscribed-rect.svg" width="100%" alt="Inscribed rectangles at the quadratic variation threshold and on distorted spirals"></a>
<p><b><a href="inscribed-rectangles-distorted-spirals">Inscribed rectangles at the quadratic variation threshold and on distorted spirals</a></b><br>
Toeplitz asked in 1911 whether every Jordan curve contains the corners of a square, and the rectangle version asks the same for every shape. Asano and Ike answered it for Liouville regular curves. Curves whose disjoint pieces span convex hulls of bounded total area are Liouville regular, which covers finite 2-variation, the endpoint of Li and Pan's range of p below 2, and so are curves whose short arcs obey diam ≤ C d^α with α above 1/3. On spirals a direct argument works instead: the squared distances from any point to opposite corners of a rectangle have equal sums, so a sign change in the drops of the squared radius gives a rectangle, and a blow-up and rigidity argument extends this to bi-Lipschitz images of spirals that are not Liouville regular. Version 2 shows the exponent 1/3 is sharp through an integral test, extends the distortion result to every radius with r(t+1)/r(t) → 1, and handles arcs whose winding reverses. Square cases of several results appeared earlier in research notes, which the paper credits.<br>
<sub><a href="inscribed-rectangles-distorted-spirals/paper">paper</a> · <a href="inscribed-rectangles-distorted-spirals/lean">Lean</a> · <a href="inscribed-rectangles-distorted-spirals/verify">code</a> · Algebraic and elementary steps in Lean 4 (23 results, standard axioms, 17 mutants); the analysis by hand, every proof checked by two models; Python and Wolfram rechecks sharing no code</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="phyllotaxis-lattice"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/phyllotaxis-lattice.svg" width="100%" alt="Fibonacci transitions from lattice fronts"></a>
<p><b><a href="phyllotaxis-lattice">Fibonacci transitions from lattice fronts</a></b><br>
Disks are stacked on a cylinder, each at the lowest place touching two others, with diameters shrinking at a rate h. From the regular (1,2) lattice front the first N parastichy transitions are monotone Fibonacci transitions once h < 10⁻⁸/F₍N+4₎: contact between shrinking disks is a fixed hyperbolic distance, and a system of edge labels is preserved exactly by every move. The guarantee is not uniform at the rates tested: certified computations show the stages overlap within 230, 700 and 1430 transitions at h = 2/25, 1/20 and 1/50, and at a fixed stage the spread divided by h has several limits as h → 0.<br>
<sub><a href="phyllotaxis-lattice/paper">paper</a> · <a href="phyllotaxis-lattice/verify">code</a> · No Lean; finite theorem by hand, breakdown certified in MPFR with an automated checker, every check mutation-tested; checked by two models</sub></p>
</td>
<td width="50%" valign="top">
<a href="stembridge-two-row-tp2"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/stembridge-tp2.svg" width="100%" alt="Two-row monomial immanants on TP₂ matrices"></a>
<p><b><a href="stembridge-two-row-tp2">Two-row monomial immanants on TP₂ matrices</a></b><br>
Stembridge asked in 1992 whether nonnegative 2 × 2 minors are enough to make a two-row monomial immanant nonnegative; the totally nonnegative case was known since Wolfgang. Yes for every two-row shape with at most eight boxes, by exact certificates of coefficientwise positivity in a multiplicative parametrisation (up to 5.6 million nodes), each accepted by two independent checkers; yes for every matrix of rank at most two; and the lowest nonzero layer of the parametrisation is always nonnegative. The general case was settled later: see Two-row monomial immanants are nonnegative on TP₂ matrices.<br>
<sub><a href="stembridge-two-row-tp2/paper">paper</a> · <a href="stembridge-two-row-tp2/verify">code</a> · No Lean; certificates checked by two independent checkers sharing no code with the search, mutation-tested</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="odd-approximations-of-pi"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/odd-pi.svg" width="100%" alt="An inequality governed by the odd approximations of π"></a>
<p><b><a href="odd-approximations-of-pi">An inequality governed by the odd approximations of π</a></b><br>
MathOverflow 354383 asks whether |Σ xₖeⁱᵏ|² ≤ (2 + n/4) Σ xₖ² for non-negative weights. The best constant is finite exactly when Σ qᵣ₊₁/qᵣ³ converges over the odd continued-fraction denominators of 1/(2π), for every irrational rotation: even denominators such as 710 (from 355/113) do no harm, because the matching Fourier mode vanishes. For π the maximum over n ≤ 10³⁰⁵⁰ lies in [1.0466327, 1.0466384]; the constant 2 holds for all n under an explicit condition on the expansion beyond 3000 certified terms, and settling it either way needs approximation results at exponent 4.<br>
<sub><a href="odd-approximations-of-pi/paper">paper</a> · <a href="odd-approximations-of-pi/lean">Lean</a> · <a href="odd-approximations-of-pi/verify">code</a> · Reformulation, Fourier expansion, upper and lower bounds in Lean; 3000-term interval certificate with an independent recheck</sub></p>
</td>
<td width="50%" valign="top">
<a href="fences-orbit-maximisers"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/fences-orbits.svg" width="100%" alt="Fences do not maximise orbits of linear extensions"></a>
<p><b><a href="fences-orbit-maximisers">Fences do not maximise orbits of linear extensions</a></b><br>
A disjoint union of fences has the most orbits of linear extensions exactly for n ≤ 7, n = 9 and n = 13; Richard Stanley's question.<br>
<sub><a href="fences-orbit-maximisers/paper">paper</a> · <a href="fences-orbit-maximisers/lean">Lean</a> · <a href="fences-orbit-maximisers/verify">code</a> · Theorem 2 for n ≥ 181 in Lean, and n = 13 in Lean from its enumerations; the other cases by exact computation</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="colour-the-points"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/seven-colours.svg" width="100%" alt="Colour the points, not the plane"></a>
<p><b><a href="colour-the-points">Colour the points, not the plane</a></b><br>
Points pairwise ≥ 1 apart contain N/7 pairwise more than √3 apart, but no tiling with seven colours proves it: every tiling scheme needs (1 + √3)² ≈ 7.46 colours, and nine half-open hexagon classes suffice.<br>
<sub><a href="colour-the-points/paper">paper</a> · <a href="colour-the-points/lean">Lean</a> · <a href="colour-the-points/verify">code</a> · Lemma, bound arithmetic and counterexample in Lean; eight open</sub></p>
</td>
<td width="50%" valign="top">
<a href="coins-in-a-tray"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/coins-in-a-tray.svg" width="100%" alt="Coins in a tray"></a>
<p><b><a href="coins-in-a-tray">Coins in a tray</a></b><br>
Coins of radii 1/2, …, 1/n cannot be held rigidly around the rim of a unit tray for any 5 ≤ n ≤ 1000, nor in a triangulated arrangement for 5 ≤ n ≤ 16; angle relations are decided exactly by prime-ideal valuations.<br>
<sub><a href="coins-in-a-tray/paper">paper</a> · <a href="coins-in-a-tray/lean">Lean</a> · <a href="coins-in-a-tray/verify">code</a> · Key lemmas in Lean; searches exact</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="latin-squares-small-rank"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/latin-rank.svg" width="100%" alt="Latin squares of small rank"></a>
<p><b><a href="latin-squares-small-rank">Latin squares of small rank</a></b><br>
Every Latin square of order n has rank at least 1 + 3(n−1)/(n+1), so at least 4 from n = 5 on; the least ranks up to order 8 are 1, 2, 3, 3, 5, 4, 6, 4.<br>
<sub><a href="latin-squares-small-rank/paper">paper</a> · <a href="latin-squares-small-rank/lean">Lean</a> · <a href="latin-squares-small-rank/verify">code</a> · Bound and r(6), r(8) in Lean; r(5), r(7) by exact search</sub></p>
</td>
<td width="50%" valign="top">
<a href="good-permutations-mersenne"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/good-perm.svg" width="100%" alt="Permutations with no whole-number averages"></a>
<p><b><a href="good-permutations-mersenne">Permutations with no whole-number averages</a></b><br>
The asker's permutation has no block with a whole-number average exactly when n is prime, and n = 15 and 63 have no such permutation at all; that n must be 2ᵐ − 1 is Bîsceanu's theorem.<br>
<sub><a href="good-permutations-mersenne/paper">paper</a> · <a href="good-permutations-mersenne/lean">Lean</a> · <a href="good-permutations-mersenne/verify">code</a> · Theorems in Lean; n ≤ 63 by two searches</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="broken-stick-feynman"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/broken-stick.svg" width="100%" alt="A broken stick and a Feynman diagram"></a>
<p><b><a href="broken-stick-feynman">A broken stick and a Feynman diagram</a></b><br>
The chance that six random pieces of a stick, in a fixed order, make a tetrahedron is a three-loop Feynman diagram. An exact series gives it as 0.0125749944…, not 1/79. The chance when the pieces may go in any order is still open.<br>
<sub><a href="broken-stick-feynman/paper">paper</a> · <a href="broken-stick-feynman/lean">Lean</a> · <a href="broken-stick-feynman/verify">code</a> · Series proved by hand; algebra of the Feynman identity in Lean; no finite closed form</sub></p>
</td>
<td width="50%" valign="top">
<a href="prime-squares-half-turns"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/prime-squares.svg" width="100%" alt="Prime squares and half-turns"></a>
<p><b><a href="prime-squares-half-turns">Prime squares and half-turns</a></b><br>
A p × p square, p prime, cut into p congruent pieces that are only translated or half-turned must be cut into bars; with quarter-turns too, the question is open.<br>
<sub><a href="prime-squares-half-turns/paper">paper</a> · <a href="prime-squares-half-turns/lean">Lean</a> · <a href="prime-squares-half-turns/verify">code</a> · Algebra in Lean; full question open</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="five-numbers-many-averages"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/five-numbers.svg" width="100%" alt="Five numbers, many averages"></a>
<p><b><a href="five-numbers-many-averages">Five numbers, many averages</a></b><br>
Replacing two numbers by their average, the five integers (5N, 0, 4N, 3N±5, 3N±5) with N = 2ᵏ⁺¹ need exactly k + 3 moves to become equal, so five numbers have no bound on the shortest solution.<br>
<sub><a href="five-numbers-many-averages/paper">paper</a> · <a href="five-numbers-many-averages/lean">Lean</a> · <a href="five-numbers-many-averages/verify">code</a> · In Lean; which lists are solvable is open</sub></p>
</td>
<td width="50%" valign="top">
<a href="why-the-sphere-beats-the-ball"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/sphere-ball.svg" width="100%" alt="Why the sphere beats the ball"></a>
<p><b><a href="why-the-sphere-beats-the-ball">Why the sphere beats the ball</a></b><br>
Three points on concentric spheres form an acute triangle with probability at most 1/2, equal only when the two outer radii agree; so the uniform sphere beats every rotationally invariant law in space, while in the plane moving mass inwards helps.<br>
<sub><a href="why-the-sphere-beats-the-ball/paper">paper</a> · <a href="why-the-sphere-beats-the-ball/lean">Lean</a> · <a href="why-the-sphere-beats-the-ball/verify">code</a> · Formula and bound in Lean; the disc's gain unexplained</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="raising-the-apex"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/raising-apex.svg" width="100%" alt="Raising the apex raises the Gaussian centroid"></a>
<p><b><a href="raising-the-apex">Raising the apex raises the Gaussian centroid</a></b><br>
Raise a triangle's apex along the perpendicular through a point of its base and the Gaussian centre of mass rises, in every dimension and wherever the Gaussian is centred; whether it always pins down the moving vertex is open.<br>
<sub><a href="raising-the-apex/paper">paper</a> · <a href="raising-the-apex/lean">Lean</a> · <a href="raising-the-apex/verify">code</a> · Steps after Prékopa's theorem in Lean; oblique case open</sub></p>
</td>
<td width="50%" valign="top">
<a href="sixteen-words"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/sixteen-words.svg" width="100%" alt="Sixteen words cover all 15-bit strings"></a>
<p><b><a href="sixteen-words">Sixteen words cover all 15-bit strings</a></b><br>
Deleting five bits from every 15-bit string can leave just 16 different strings, down from 17 in 2013, so the growth rate of the n/3-deletion problem is at most 16^(1/15) < 1.2031; among symmetric sets 16 is optimal.<br>
<sub><a href="sixteen-words/paper">paper</a> · <a href="sixteen-words/lean">Lean</a> · <a href="sixteen-words/verify">code</a> · Rate argument in Lean; cover and optimality by certified computation</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="unit-hexagon-diameter"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/hexagon.svg" width="100%" alt="Six matchsticks in a square"></a>
<p><b><a href="unit-hexagon-diameter">Six matchsticks in a square</a></b><br>
No simple loop of six unit sticks fits in a unit square: the six-stick case of an open parity question.<br>
<sub><a href="unit-hexagon-diameter/paper">paper</a> · <a href="unit-hexagon-diameter/lean">Lean</a> · <a href="unit-hexagon-diameter/verify">code</a> · Partly in Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="randomized-pascal-triangle"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/pascal.svg" width="100%" alt="A randomized Pascal triangle"></a>
<p><b><a href="randomized-pascal-triangle">A randomized Pascal triangle</a></b><br>
The expected average blows up whenever p ≥ 0.232; whether it does for every p > 0 is open.<br>
<sub><a href="randomized-pascal-triangle/paper">paper</a> · <a href="randomized-pascal-triangle/lean">Lean</a> · <a href="randomized-pascal-triangle/verify">code</a> · In Lean</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="power-two-tree-labels"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/power-two-tree.svg" width="100%" alt="Labelling binary trees by powers of two"></a>
<p><b><a href="power-two-tree-labels">Labelling binary trees by powers of two</a></b><br>
Every tree with at most 24 vertices can be labelled 0 to n − 1 with power-of-two steps; five constructions and an exact rule for universal label sets narrow any counterexample.<br>
<sub><a href="power-two-tree-labels/paper">paper</a> · <a href="power-two-tree-labels/lean">Lean</a> · <a href="power-two-tree-labels/verify">code</a> · Constructions and lemmas in Lean; searches by two programs</sub></p>
</td>
<td width="50%" valign="top">
<a href="wandering-over-divisors"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/divisor-walk.svg" width="100%" alt="Wandering over the divisors of 10ⁿ"></a>
<p><b><a href="wandering-over-divisors">Wandering over the divisors of 10ⁿ</a></b><br>
Players multiply by 2 or 5 or divide by 10, never repeating a divisor. The tournament's natural answer fails from 10⁶ on, and the second player beats whole families of openings on every board.<br>
<sub><a href="wandering-over-divisors/paper">paper</a> · <a href="wandering-over-divisors/lean">Lean</a> · <a href="wandering-over-divisors/verify">code</a> · Theorems in Lean; tables by two programs</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="every-taxicab-distance-once"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/taxicab.svg" width="100%" alt="Eleven points, distances 1 to 55"></a>
<p><b><a href="every-taxicab-distance-once">Eleven points, distances 1 to 55</a></b><br>
Eleven lattice points whose 55 taxicab distances are exactly 1 to 55; with the parity count (n or n − 2 a square), placements exist for every allowed n ≤ 15.<br>
<sub><a href="every-taxicab-distance-once/paper">paper</a> · <a href="every-taxicab-distance-once/lean">Lean</a> · <a href="every-taxicab-distance-once/verify">code</a> · Parity count and n = 11 in Lean; n ≥ 16 open</sub></p>
</td>
<td width="50%" valign="top">
<a href="cube-unfoldings-tile-space"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/cube-unfoldings.svg" width="100%" alt="Unfolded cubes that tile space"></a>
<p><b><a href="cube-unfoldings-tile-space">Unfolded cubes that tile space</a></b><br>
Every one of the 502,110 unfoldings of the six-dimensional cube tiles five-space with its point reflection, extending Firet's five-cube result.<br>
<sub><a href="cube-unfoldings-tile-space/paper">paper</a> · <a href="cube-unfoldings-tile-space/lean">Lean</a> · <a href="cube-unfoldings-tile-space/verify">code</a> · Certificates, two checkers; lemmas in Lean</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="balanced-tree-agreement-subtrees"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/balanced-mast.svg" width="100%" alt="How much two balanced trees must share"></a>
<p><b><a href="balanced-tree-agreement-subtrees">How much two balanced trees must share</a></b><br>
Two balanced trees on n leaves always agree on at least n^0.243 leaves, and some on only n^(5/11); Martin and Thatte conjectured n^(1/2).<br>
<sub><a href="balanced-tree-agreement-subtrees/paper">paper</a> · <a href="balanced-tree-agreement-subtrees/lean">Lean</a> · <a href="balanced-tree-agreement-subtrees/verify">code</a> · Lean, except one certified inequality</sub></p>
</td>
<td width="50%" valign="top">
<a href="math-magic-problems"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/slabs.svg" width="100%" alt="Cubes cut into slabs"></a>
<p><b><a href="math-magic-problems">Cubes cut into slabs</a></b><br>
A cube made of one k-slab for each k ≤ n has side at most n(n+1)/2, and none exists for n = 4, 5, 6; Friedman conjectures infinitely many.<br>
<sub><a href="math-magic-problems/paper">paper</a> · <a href="math-magic-problems/verify">code</a> · Bound by hand, n = 4 to 6 by two searches</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="span-maximising-chains"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/chains.svg" width="100%" alt="The chain that reaches farthest"></a>
<p><b><a href="span-maximising-chains">The chain that reaches farthest</a></b><br>
Every best chain has lengths rising then falling; exactly three orders occur for four segments, and the general count is open.<br>
<sub><a href="span-maximising-chains/paper">paper</a> · <a href="span-maximising-chains/lean">Lean</a> · <a href="span-maximising-chains/verify">code</a> · Shape theorem in Lean</sub></p>
</td>
<td width="50%" valign="top">
<a href="polyomino-rectangle-parity"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/polyomino-parity.svg" width="100%" alt="Polyomino rectangles by parity"></a>
<p><b><a href="polyomino-rectangle-parity">Polyomino rectangles by parity</a></b><br>
One copy of every hole-free n-omino tiles no rectangle for n = 8, 10 or 16, because the pieces' checkerboard imbalances add up to 2 mod 4 (for n = 16, over 11,230,003 pieces). Sizes 9 and 11 to 15 stay open.<br>
<sub><a href="polyomino-rectangle-parity/paper">paper</a> · <a href="polyomino-rectangle-parity/lean">Lean</a> · <a href="polyomino-rectangle-parity/verify">code</a> · Parity argument in Lean; totals by two enumerations</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="boomerangs-polya-orchard"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/boomerangs.svg" width="100%" alt="Boomerangs in Pólya's orchard"></a>
<p><b><a href="boomerangs-polya-orchard">Boomerangs in Pólya's orchard</a></b><br>
With trees of radius r at the lattice points, a circular arc from the origin can see farther than any straight line: between 4/r − 10 and 28/r². The true order of growth is open.<br>
<sub><a href="boomerangs-polya-orchard/paper">paper</a> · <a href="boomerangs-polya-orchard/lean">Lean</a> · <a href="boomerangs-polya-orchard/verify">code</a> · Bounds in Lean; arcs certified exactly</sub></p>
</td>
<td width="50%" valign="top">
<a href="binary-word-polynomials"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/binary-words.svg" width="100%" alt="Binary words with the same polynomial"></a>
<p><b><a href="binary-word-polynomials">Binary words with the same polynomial</a></b><br>
When do two binary words give tridiagonal matrices with the same characteristic polynomial? One block-reversal lemma, with complementation, explains 805 of the 822 coincidences up to length 22; 17 sporadic ones are left open.<br>
<sub><a href="binary-word-polynomials/paper">paper</a> · <a href="binary-word-polynomials/lean">Lean</a> · <a href="binary-word-polynomials/verify">code</a> · Lemma and families in Lean; census by computation</sub></p>
</td>
</tr>
</table>

### New proofs of known results

<table>
<tr>
<td width="50%" valign="top">
<a href="arrow-32-1to3"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/arrow-32.svg" width="100%" alt="A generating tree for the arrow pattern (32; 1→3)"></a>
<p><b><a href="arrow-32-1to3">A generating tree for the arrow pattern (32; 1→3)</a></b><br>
An arrow pattern asks for a classical pattern in a permutation and a value of its cycle form at the same time. Zhou and Yu asked how many permutations avoid (32; 1→3); the Omega Institute answered first, in Lean, by splitting off the last cycle. This note gives a different proof: deleting the entry 1 from an avoider leaves an avoider, and labelling each one by its right-to-left minima turns the count into walks on a stack, giving F = 1 + t − t³ with t = x(1 + t − t³)/(1 − t). For the companion question it observes that the two arrow-Wilf-equivalent classes match fixed point by fixed point, both counted by Rakotondrajao's numbers from Euler's difference table.<br>
<sub><a href="arrow-32-1to3/paper">paper</a> · <a href="arrow-32-1to3/lean">Lean</a> · <a href="arrow-32-1to3/verify">code</a> · The cubic and the refined equivalence in Lean 4 on the literal definition; every number rechecked</sub></p>
</td>
<td width="50%" valign="top">
<a href="k-path-hamiltonian-graphs"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/k-path-hamiltonian.svg" width="100%" alt="Every k-path Hamiltonian graph is (k−1)-path Hamiltonian: Parsons's theorem and a formal proof"></a>
<p><b><a href="k-path-hamiltonian-graphs">Every k-path Hamiltonian graph is (k−1)-path Hamiltonian: Parsons's theorem and a formal proof</a></b><br>
A Hamiltonian graph is k-path Hamiltonian if every path on exactly k vertices lies on a Hamiltonian cycle. Ping Zhang asked in 2016 whether that forces the same for paths on k − 1 vertices; Parsons had already proved it in 1978. This note gives a self-contained proof: if every path on m + 1 vertices can be lengthened at both ends, a stretch of a shorter path inside a longer one can be slid along and grown, by appending a vertex or by a Pósa rotation, until the whole path lies inside.<br>
<sub><a href="k-path-hamiltonian-graphs/paper">paper</a> · <a href="k-path-hamiltonian-graphs/lean">Lean</a> · <a href="k-path-hamiltonian-graphs/verify">code</a> · Lean 4 for 3 ≤ k ≤ n − 1; exhaustive check of every connected graph to 10 vertices</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="six-circles-rectangle"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/six-circles.svg" width="100%" alt="Six circles in a rectangle"></a>
<p><b><a href="six-circles-rectangle">Six circles in a rectangle</a></b><br>
The red segment is exactly as long as the rectangle is tall: a proof by classical geometry alone.<br>
<sub><a href="six-circles-rectangle/paper">paper</a> · <a href="six-circles-rectangle/lean">Lean</a> · <a href="six-circles-rectangle/verify">code</a> · In Lean, step by step</sub></p>
</td>
<td width="50%" valign="top">
<a href="mirror-inverse-trees"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/mirror-inverse.svg" width="100%" alt="Why some tree series invert to their own mirror image"></a>
<p><b><a href="mirror-inverse-trees">Why some tree series invert to their own mirror image</a></b><br>
Count plane trees in which an only child is a leaf: F = x + x² + x³ + 3x⁴ + ⋯. Stanley observed that F inverts to −F(−x) and asked why. The general answer is Parker's Inversion Theorem (1993), specialised, written out here as one sign-reversing involution for every F = x + φ(xF). New: a bijection showing Stanley's trees are the large Schröder case, a combinatorial proof of Somos's identity.<br>
<sub><a href="mirror-inverse-trees/paper">paper</a> · <a href="mirror-inverse-trees/lean">Lean</a> · <a href="mirror-inverse-trees/verify">code</a> · The involution and the Schröder records in Lean 4; two programs sharing no code, all objects to size 11</sub></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="internal-triangles-bijection"><img src="https://raw.githubusercontent.com/jvvk/jvvk/9788bb006e17b74eb002e24a8c9bd218990386f0/assets/internal-triangles.svg" width="100%" alt="Internal triangles in triangulations of a polygon"></a>
<p><b><a href="internal-triangles-bijection">Internal triangles in triangulations of a polygon</a></b><br>
A triangle is internal if no side lies on the boundary. Over all triangulations of the (n + 2)-gon there are 2·C(2n − 3, n − 4) of them, and Stanley asks for a direct bijective proof. One is implicit in Dershowitz and Zaks (1989), specialised here for the first time; this note gives a different one on the polygon itself, matching each marked triangulation with a word of n − 4 U's and n + 1 D's.<br>
<sub><a href="internal-triangles-bijection/paper">paper</a> · <a href="internal-triangles-bijection/lean">Lean</a> · <a href="internal-triangles-bijection/verify">code</a> · The bijection on binary trees in Lean 4; two programs sharing no code, every triangulation to n = 12</sub></p>
</td>
<td width="50%"></td>
</tr>
</table>

## Details

Every paper, its status and exactly what was checked, and how.
<!-- visual:end -->

| Result | Kind | Status | Verified |
|---|---|---|---|
| [A group of two-valued matrices that needs more letters than rows](two-valued-matrix-groups/) | Paper | Preprint v1, 28 December 2026; not peer reviewed. Answers a question of Philip Weiss ([MathOverflow 516032](https://mathoverflow.net/q/516032)): a group of real n × n matrices whose entries take only two values need not embed in S_n. There is one with n = 64 and entries ±1/4 that embeds in S_m exactly when m ≥ 96. The answer is yes for prime n and for 2 ≤ n ≤ 8. The smallest n for which it is no is open. | Both theorems formalised in Lean 4, standard axioms only. The cases left for n = 6 and 8 are proved in Lean only. The counterexample is also checked by separate programs, and the number 96 by a GAP search. |
| [Does more contact tracing always lower the reproduction number?](contact-tracing-reproduction-number/) | Paper | Preprint v1, 28 December 2026; not peer reviewed. Proves the conjecture of Zhang and Britton (Bull. Math. Biol. 84, 2022) that in an SIR epidemic with testing and contact tracing the individual reproduction number decreases in the tracing probability and in the testing fraction, by a closed formula that follows from their 2025 paper; the formula printed in 2022 has a slip in one denominator. In a growing epidemic the average over the people infected so far is larger than this number, and it also decreases in the tracing probability. Its dependence on the testing rate stays open. [doi:10.5281/zenodo.25719990](https://doi.org/10.5281/zenodo.25719990) | Formulas and inequalities in Lean 4 (v4.36.0, standard axioms, 18 mutants rejected); the branching-process limit theorem is cited, not formalised. Numbers recomputed by a separate program and compared with simulations, 8 planted errors rejected |
| [Cops can need a long time to win on a tournament](tournament-capture-time/) | Paper | Preprint v1, 28 December 2026; not peer reviewed. Answers Question 2 of Khatri et al. (arXiv:1811.06155), due to V. Slívová (2015): no constant bounds the capture time of tournaments. For each fixed k ≥ 2 the largest capture time of an n-vertex tournament with cop number k is of order n^(k+1), which matches the general upper bound. | Hand proof for every k. Exact capture times by computer for two cops on six tournaments; steps of the proof tested for k up to 4. Not formalised. |
| [Words that stay delicate under many changes](delicate-words/) | Paper | Preprint v1, 28 December 2026; not peer reviewed. Answers Question 21 of Przybocki (Electronic J. Combinatorics 29(3), 2022): a word is k-delicate if changing between 1 and k letters always creates a forbidden repetition. Such words exist for every k among overlap-free binary words, where the nearest other word to a Thue–Morse block of length 2^r is at distance exactly 2^(r−2), but not among cube-free binary words (changes inside 480 consecutive letters always suffice) or square-free words over three letters (at most 1082 changes). | Three theorems in Lean 4 (v4.36.0; the first on standard axioms, the other two also on compiled checks by `native_decide`; 39 mutants rejected); the finite estimates confirmed by separate programs, 12 planted errors rejected |
| [Myopic play is optimal in Feldman's bandit with any number of arms](feldman-bandit-myopic/) | Paper | Preprint v1, 28 December 2026; not peer reviewed. Proves the conjecture of Nouiehed and Ross (J. Appl. Probab. 55, 2018): when one arm wins with probability a and each other arm with probability b, always playing the likeliest winner maximises the probability of at least k wins in n plays, for every number of arms, every prior and all k and n (two arms: Chen, Lin and Zhang, 2024). For general payoffs and at least two arms, always playing an arm most likely to be special is optimal exactly when the special arm is at least as good as another arm for a single play at every fortune. [doi:10.5281/zenodo.25716181](https://doi.org/10.5281/zenodo.25716181) | Both theorems in Lean 4 for strategies without extra randomness, the second for bounded Borel utilities (v4.36.0, standard axioms, 22 mutants rejected); the numbers in the paper recomputed in exact arithmetic, 7 planted errors rejected. |
| [The largest cyclic critical group on a star or a complete graph](star-critical-groups/) | Paper | Preprint v1, 28 December 2026; not peer reviewed. Proves Conjecture 25 of Archer, Diaz-Lopez, Glass and Louwsma (Electronic J. Combinatorics 31(1), 2024): for n ≥ 4 the largest cyclic critical group of an arithmetical structure on the star with n leaves, or on the complete graph with n vertices, has order aₙ₋₁, where a₁ = 1 and aₖ₊₁ = aₖ² + aₖ. | Theorem in Lean 4 from the definition of the critical group (v4.36.0, standard axioms, 19 mutants rejected); all structures for n = 4, 5, 6 listed, 7 planted errors rejected |
| [Eternal domination and clique covering in triangle-free graphs](triangle-free-eternal-domination/) | Paper | Preprint v1, 27 December 2026; not peer reviewed. Answers Question 7.2 of Klostermeyer and Mynhardt (Discuss. Math. Graph Theory 35, 2015): every Hadamard matrix of order t ≥ 28 gives a connected triangle-free graph on 4t − 1 vertices with independence number and eternal domination number 2t − 1 and clique covering number 2t. The gap can be any positive integer. A graph on 27 vertices is found by computer; the smallest order, between 15 and 27, stays open. | Theorem except connectedness in Lean 4 (v4.36.0, standard axioms, 23 mutants rejected); strategy played for t = 28, 32 and 64, 6 planted errors rejected; the 27-vertex graph checked by two independent programs |
| [Every digraph has a weak-odd covering with two colours](weak-odd-coverings/) | Paper | Preprint v1, 27 December 2026; not peer reviewed. Answers Question 4.2 of Hernández-Cruz, Petruševski and Škrekovski (Ars Math. Contemp. 22, 2022): if an arc may receive both colours, two colours suffice for every finite digraph, loops and parallel arcs included (tournaments were known). The least number of arcs with both colours is not treated. | Theorem in Lean 4 (v4.36.0, standard axioms, 13 mutants rejected); construction run on 21,030 small and 180,000 random digraphs and checked from the definition, 9 planted errors rejected |
| [Critical graphs in which all maximum independent sets overlap](critical-graphs-overlap/) | Paper | Preprint v1, 27 December 2026; not peer reviewed. Disproves Conjecture 3.3 of Deniz, Levit and Mandrescu (Art Discrete Appl. Math. 6, 2023), which follows a question of Krüger (2015): for every n ≥ 18 there is a connected edge α-critical graph on n vertices without two disjoint maximum independent sets, and overlaps of any size k can be forced. Orders 13 to 17 stay open. | Both theorems in Lean 4 (v4.36.0, standard axioms, 18 mutants rejected); the graphs checked by two further programs, 7 planted errors rejected; no counterexample up to 12 vertices by computation only |
| [Almost every unfolding of the high-dimensional cube tiles space](cube-unfoldings-almost-all/) | Paper | Preprint v1, 27 December 2026; not peer reviewed. Almost all cases of O'Rourke's question (MathOverflow 392890, 2021): as d tends to infinity, the proportion of unfoldings of the d-cube that tile (d−1)-space by translates of the unfolding and its point reflection tends to one, also when each shape is counted once; the number of shapes is (1+o(1))·exp(−1+e⁻²/2+e⁻⁴/4)·(2d)^(2d−2)/(2^d·d!), as Gunning predicted in 2022. Whether every unfolding tiles stays open. [doi:10.5281/zenodo.25691695](https://doi.org/10.5281/zenodo.25691695) | The three theorems in Lean 4 (v4.36.0, standard axioms, 26 altered statements rejected), with shapes counted up to cube symmetry; that these are polycubes up to isometry is by hand. Examples, identities, d ≤ 4 and the table checked by a program with planted errors |
| [Finitely many central configurations for six bodies with comparable masses](six-body-finiteness/) | Paper | Preprint v1, 27 December 2026; not peer reviewed. Two families of masses in Smale's sixth problem: six positive masses have finitely many planar central configurations when the largest is at most four times the smallest, more generally when 1/√a + 1/√b ≥ 1/√c for the two largest masses a, b and the smallest c, and when five masses are equal and the sixth is arbitrary. The question for all six-body masses stays open. [doi:10.5281/zenodo.25688389](https://doi.org/10.5281/zenodo.25688389) | By hand (not formalised); polynomial inequalities checked by exact programs, 25 planted errors rejected |
| [Saari's conjecture when all bodies but one stay on a moving line](saari-all-but-one-collinear/) | Paper | Preprint v1, 27 December 2026; not peer reviewed. A case of Saari's conjecture (1970), any n ≥ 5 and any positive masses: a planar n-body motion with constant moment of inertia turns as a rigid body if all bodies but one stay on a common moving line. These motions are exactly the rotating collinear central configurations. The general conjecture stays open. [doi:10.5281/zenodo.25684488](https://doi.org/10.5281/zenodo.25684488) | By hand in general (not formalised); in Lean 4 if the last body is on the line at some time (standard axioms only, 25 altered statements rejected); printed formulas recomputed in exact arithmetic |
| [t-tone colourings of long cycles, and 3-tone colourings of trees](t-tone-cycles-and-trees/) | Paper | Preprint v1, 27 December 2026; not peer reviewed. Proves Conjecture 4.5 of Cranston and LaFayette (2023): for every t ≥ 2, τ_t(C_n) = τ_t(P_n) for all large n (t ≤ 5 was known). Proves the case t = 3 of Conjecture 1 of Bennett and Nichols (2025): every tree of maximum degree Δ ≥ 2 has the same 3-tone chromatic number as the star with Δ leaves (known for Δ ≤ 7); t ≥ 4 is not treated. | Both theorems in Lean 4 (v4.36.0, standard axioms, 22 mutants rejected); the packing numbers that give the value for stars are quoted; constructions tested from the definitions by two programs for small parameters, 7 planted errors rejected |
| [A Maker-Breaker game with unit fractions: Maker can win on {1, …, p²}](maker-breaker-prime-squares/) | Paper | Preprint v1, 27 December 2026; not peer reviewed. Disproves Conjecture 5.6 of Gaiser and Horn (Integers 24, 2024), f(k, −1) = k+2 when k+1 is the square of an odd prime: Maker already wins on {1, …, p²} for p = 43 and for every prime p ≡ 82 (mod 143). Which other primes behave like this stays open. | Maker's wins in Lean 4 (v4.36.0, standard axioms, 9 mutants rejected); the lower bound k+1 is quoted from Gaiser and Horn; line of play checked in exact arithmetic for all p < 60000 in the family, 5 planted errors rejected |
| [Unimodal genus distributions for products of cubic outerplanar graphs and for planar graphs of bounded degree](genus-unimodality/) | Paper | Preprint v1, 26 December 2026; not peer reviewed. Partial results on Mohar's conjecture that every genus distribution is unimodal (JCTB 2026, Conjecture 10) and Gross's question for cubic outerplanar graphs (2011). Proves unimodality for every finite product of the Chen–Yang tree polynomials of diameter at most four, for every forest with expected matching deficit at most 1/2 or above an absolute constant (so all but an exponentially small proportion of 2-connected cubic outerplanar multigraphs), and for large simple planar graphs of bounded degree, 2-connected and 3-edge-connected, with small cuts (in particular bounded treewidth); the general conjecture stays open | Proofs on paper, refereed by a second model with a fix check; Proposition 11 by two exact certificates sharing no code; the product lemma, branch formula and rank formula checked by separate programs; 11 planted errors rejected; no Lean |
| [Curves that pairwise meet exactly once can have superlinearly many touching pairs](touching-pairs-of-curves/) | Paper | Preprint v2, 27 December 2026 (v1: 26 December 2026); not peer reviewed. Disproves Pach's conjecture (in print since Györgyi–Hujter–Kisfaludi-Bak 2015; restated open by Ackerman–Keszegh 2026 and Fuladi–Saghafian 2026) that n Jordan arcs, every two meeting exactly once and no three through a point, have O(n) touching pairs. For every d there are 2^d such arcs, all starting on a common circle, whose touching graph is the hypercube Q_d: ½ n log₂ n touching pairs, every arc touching log₂ n others; at least ¼ n log₂ n for every n. New in v2: a matching upper bound when all arcs start on one closed curve and stay on one side of it (grounded families), so the maximum there is of order n log n. For arbitrary families the best upper bound stays O(n^(3/2)). | Proofs on paper, cold-checked step by step by a second model; the finite closure behind the all-dimensions step computed by two programs sharing no code (445 and 533 states, the same 246 four-arc diagrams); full diagrams to d = 8; 122 altered rule sets rejected; the finite search behind the upper bound (16 forbidden sequences, at most six arcs) done by two programs sharing no code; 23 planted errors rejected; no Lean |
| [The probability that a Gaussian random polynomial is Hurwitz or Schur stable](random-stable-polynomials/) | Paper | Preprint v2, 26 December 2026 (v1: 25 December 2026); not peer reviewed. Partial answer to Gasull's Problem 21 (2021): the probability p_n that a polynomial with independent standard normal coefficients has all roots in the left half-plane strictly decreases, p_n < √(n/2^(n−1)) p_(n−1), and p_n ~ C·2^(−n(n+1)/2)(πn)^(n/4). For the unit disc, q_n = ρ^(n+o(n)) with 1/2 ≤ ρ ≤ 0.6586, q_1 > … > q_21, and q_n decreases on a set of degrees of lower density greater than 7/12; strict decrease for every n stays open. | Proofs on paper, refereed by a second model with a fix check; the two stability recursions, the Schur–Cohn determinant and the Section 8 constants and density argument in Lean 4 (v4.36.0, standard axioms, 20 mutants rejected); q_1 > … > q_8 and q_1 > … > q_21 by certified computations with independent rechecks sharing no code; 9 + 4 planted errors rejected |
| [Primitive solutions of m σ(m) = n σ(n): counting and small supports](n-times-sigma/) | Paper | Preprint v1, 25 December 2026; not peer reviewed. Partial results on Guy's problem B11 (Moser: infinitely many primitive solutions of m σ(m) = n σ(n)? Guy: is m/n bounded?); both questions stay open. At most N^(4/17+o(1)) primitive solutions up to N; the solution count is κX + O(X^(4/17+ε)), the asymptotic Guy credits to Erdős (1959), whose paper treats σ(a)/a = σ(b)/b; infinitely many primitive solutions exactly when the mean square of the error tends to infinity; no solution on two primes; one family of three-prime shapes forced to Mersenne pairs. | Counting theorems on paper, refereed by a second model; small-support results in Lean 4 (v4.36.0, standard axioms, 47 mutants rejected); computations to 1.5·10^6 and a record pair (ratio 2.3623…) by two programs sharing no code; 10 planted errors rejected |
| [Primitive Heron triangles with a common perimeter and area](heron-primitive-area-perimeter/) | Paper | Preprint v1, 25 December 2026; not peer reviewed. Partial answer to Bremner's question (Ann. Math. Inform. 33 (2006)): how many primitive Heron triangles can share a perimeter and an area; he knew no four. Proves that infinitely many pairs (P, A) are shared by at least five primitive triangles, that each of the counts 1, 2 and 3 occurs exactly infinitely often (Green–Tao–Ziegler on six linear forms), and that on any ray A = rP²/4 the count is eventually at most 2^(ρ−1), ρ the rank of an attached elliptic curve. Whether the count is unbounded stays open. | Proofs on paper, refereed by a second model; in Lean 4 (v4.36.0, standard axioms, 31 theorems, 12 mutants rejected): every identity, the seed point's square condition and gcds, the certificates' data and the curve model; exact counts and the seed by two programs with no shared code; infinite order and ranks in PARI/GP; 24 planted errors in the programs rejected |
| [A generating tree for the arrow pattern (32; 1→3)](arrow-32-1to3/) | Paper | Preprint v1, 25 December 2026; not peer reviewed; new proof of a known result. Zhou and Yu (arXiv:2609.29392) asked for the number of permutations avoiding the arrow pattern (32; 1→3) and whether (12; 3→3) and (23; 1→1) are arrow-Wilf-equivalent; both were first proved, in Lean, by the Omega Institute (trureturing PRs #11203 and #9968, September 2026). A second proof of the enumeration by a delete-the-minimum generating tree whose labels behave like a stack: F = 1 + t − t³ with t = x(1 + t − t³)/(1 − t), an explicit double sum, growth rate 5.48443…; and a refinement of the equivalence by the largest and smallest fixed points, with generating function e^(−z)/(1 − y − z). | Lean 4 (v4.34.0, standard axioms), on the literal definition: Theorem 1.1 as the cubic, Theorem 1.2 as the refined identity, with Zhou–Yu's Theorems 3.1 and 5.5; 7 + 8 mutants rejected; every number in the paper reproduced by a script, with two rechecks sharing no code; 12 + 7 planted errors rejected |
| [A lower bound for the square-lattice connective constant from three-crossing seams](saw-three-crossing-seams/) | Note | Preprint v3, 13 December 2026. Not peer reviewed. Partial progress on the connective constant of the square lattice: μ > 2^64/7006564951765643774 > 2.63278 for self-avoiding walks (refereed bound 2.625622, Jensen 2004; estimate 2.638159). Recorded in Tao's optimization-problems list, constant 38a. No paper: the proof is `proof.md`. | Lean 4 (v4.36.0, standard axioms, 51 modules): the bridge decomposition, seam chains, subsolution lemma and every numerical step, conditional only on the raw interval outputs of the two strip programs (`ComputedFacts`); 10 mutants rejected; certificate reproduced by an independent uncached replay and by an independent recomputation (292,625 entries), and replayed by a third party on PR #789 |
| [The P-positions of two-heap ALBUS](albus-two-heaps/) | Paper | Preprint, 24 December 2026. Not peer reviewed. Solves the two-heap case of ALBUS (Nim where a player may not remove a number equal to any current heap size), recorded as unsolved in Nowakowski's list (Games of No Chance 6, 2025, problem A19); a claimed solution under the earlier name JENNIFER had not been written down as of 2020. The P-positions are {k, k} and {k, 2k} with v2+v3+v5 of k even, and {2k, 3k}, {3k, 5k} with k odd and v3(k), v5(k) even; every heap size is the larger heap of exactly one P-position. | Lean 4 (v4.36.0, standard axioms, no hypotheses, 10 mutants rejected): the theorem as the recursive characterisation of the P-positions, with uniqueness; independent Python outcome computation for both heaps at most 1000 and the partner sets to 100,000; 8 planted errors rejected |
| [Primitive solutions of m d(m) = n d(n) and symmetric primes](n-times-divisor-count/) | Paper | Preprint, 24 December 2026. Not peer reviewed. Answers Guy's problem B12 (Unsolved Problems in Number Theory): m d(m) = n d(n), d the number of divisors, has infinitely many primitive solutions, under Guy's definition and under the finer one of OEIS A338385. New: for primes p < q a solution with m/n = p/q exists exactly when {p, q} is a symmetric pair (gcd(p − 1, q − 1) = q − p) or {2, 3}, and then m = p^x q^(qx−1), n = p^(x−1) q^(qx) is the only primitive one. Infinitely many symmetric pairs: Banks, Pollack and Pomerance (2019). | Lean 4 (v4.36.0, standard axioms, 16 mutants rejected): the reduction, existence and uniqueness, and the theorem from the Banks-Pollack-Pomerance lemma (a stated hypothesis), also directly from Maynard's theorem (a stated hypothesis); independent Python recount to n = 300,000 against OEIS A338385; 11 planted errors rejected |
| [Right triangles with a given area plus perimeter](right-triangle-area-plus-perimeter/) | Paper | Preprint, 24 December 2026. Not peer reviewed. An early Greek manuscript (Dickson II, p. 176; Heron, Geometrica 24) asks for the right triangle whose area plus perimeter is a given A. Proves that almost every attained value comes from exactly one integer right triangle (shared values number O(√X (log X)^(1−1/500)) against (I/π²)√X log X triangles), and that at least (X/7776)^(1/10) − 2 values up to X come from two or more, by an explicit polynomial family. Census to 10¹⁵: 98 values from three triangles, none from four. Whether R is bounded stays open. | Density theorem on paper (square sieve with the Weil bound, multiplicative large sieve, Erdős multiplication-table argument), refereed by a second model; collision identity and the Theorem 2 family in Lean 4 (v4.36.0, standard axioms, 11 mutants rejected); census in C with an independent Python recheck to 10⁹; 15 planted errors in the programs rejected |
| [A number and its square as sums of two consecutive squares, and de Jonquières' generalisation](consecutive-squares-jonquieres/) | Paper | Preprint, 24 December 2026. Not peer reviewed. Proves de Jonquières' 1878 claim that 5 is the only y > 1 with y and y² both sums of two consecutive squares (Dickson II, p. 488: his proof covered only prime y), and shows his generalisation false: y and y² of the form x² + t(x+1)² also occur for t = 17 (21, 441) and t = 77 (309), and t = 7 has two numbers (11, 781). All solutions for t ≤ 150. Whether the list {1, 2, 4, 5, 7, 9, 17, 77} is complete stays open. | Reduction in Lean 4 (v4.36.0, standard axioms, 11 mutants rejected): L divides 2t and the conic, the square case, the counterexamples and the identities of the t = 1 proof; unique factorisation steps on paper; conics and quartic Thue equations solved by PARI/GP's unconditional solver, with and without congruence filters; independent Python search; 14 planted errors in the programs rejected |
| [Almost-prime points on Catalan's spheres x² + y² + z² = 3m²](catalan-three-prime-squares/) | Paper | Preprint, 24 December 2026. Not peer reviewed. Catalan's claim (1877; Dickson II, p. 266) that 3m² is a sum of three prime squares, with primes replaced by almost-primes: for every large odd m prime to 5, ≫ m^(1−ε) points with at most 8 prime factors in each coordinate and 16 in all; for a positive proportion of m, at most 5 in each and 8 in all. The general-n record is 27 and 67. The prime claim stays open. | Proof on paper (checked line by line, cross-checked by a second model, one referee review and a fix check); the sieve constants certified in exact arithmetic and recomputed independently in floating point; the search to m = 60 000, confirmed to 10⁴ by a second program with no shared code; in Lean 4: the elementary layer (failures at m = 1, 3, the quaternion identity, anisotropy, injectivity); 28 planted errors rejected |
| [Every finite set is the sequential spectrum of a connected graph](sequential-spectrum/) | Paper | Preprint, 23 December 2026. Not peer reviewed. Proves Slater's Conjecture 17 (Graph Theory: Favorite Conjectures and Open Problems 1, 2016, Ch. 14): for every finite set S of positive integers some connected graph, with a number of vertices and edges polynomial in max S, is k-sequential if and only if k ∈ S. Existence proof with a random graph. | On paper (checked line by line, one referee review). In Lean 4: the theorem without the bound on the size. The intended labellings tested by computer |
| [Every finite set is the graceful spectrum of a connected graph](graceful-spectrum/) | Paper | Preprint, 23 December 2026. Not peer reviewed. Proves Slater's Conjecture 15 (Graph Theory: Favorite Conjectures and Open Problems 1, 2016, Ch. 14): for every finite set S of positive integers some connected graph, with a number of vertices polynomial in max S, is k-graceful if and only if k ∈ S. Existence proof with a random graph. | On paper (checked line by line, one referee review), not formalised; the intended labelling tested on 40 random sets, 480 planted errors rejected; rigidity rests on the proof alone. |
| [Areas shared by exactly k Pythagorean triangles](fermat-equal-area-exact-k/) | Paper | Preprint v2, 23 December 2026 (v1: 22 December 2026). Not peer reviewed. For every k ≥ 0, infinitely many positive integers are the area of exactly k integer right triangles; Fermat (1643) claimed only "as many as one pleases". Exact formula: with Q = (25/4, −35/8) on y² = x³ − 36x and e_n half the square root of the denominator of x(nQ), the area 6e_n² is shared by exactly τ(n) triangles. v2 adds the same for triangles with a 120° angle (ab = 20e′_n², y² = x(x+5)(x−15)). | Proof on paper (primitive divisors cited from Everest, McLaren and Ward 2006, four small cases computed); four checkers, in two pairs with no shared code, check the curve data, the primitive divisors for m ≤ 60, the counts for n ≤ 6 (right triangles) and n ≤ 5 (120° triangles); 26 planted errors rejected; v2's primitive divisors for the 120° curve by an explicit Everest-McLaren-Ward bound proved in the paper, its constants checked in exact rational arithmetic. |
| [Integers that are sums of two positive cubes in exactly k ways](taxicab-exact-k/) | Paper | Preprint v3, 24 December 2026 (v1: 22 December 2026; v2 adds differences; v3 adds Lean). Not peer reviewed. For every k ≥ 0, infinitely many positive integers are sums of two positive cubes in exactly k ways; classically only "at least k" was known (Hardy and Wright, Theorem 412). Construction: 9(3^a D_k)^3, with D_k the lcm of the denominators of the first k positive multiples of (2, 1) on u³ + v³ = 9. v2 adds the same for differences x³ − y³, from the multiples with coordinates of opposite signs. | Proof on paper (primitive divisors cited from Everest, Ingram and Stevens 2009); two programs with no shared code check the curve data, the primitive divisors for n ≤ 60 and the counts for k ≤ 3 (differences: k ≤ 3 and k ≤ 4); 26 planted errors rejected; in Lean 4 (v4.36.0, standard axioms, 15 mutants rejected) the coordinate change, Lemmas 2 and 5 and Theorems 1 to 3 from the cited inputs taken as hypotheses. |
| [Every digraph of large order n with at most 2n−4 arcs packs with itself](self-packing-digraphs/) | Paper | Preprint, 22 December 2026. Not peer reviewed. Proves Żak's Conjecture 13 (attributed to Benhocine and Wojda; MathOverflow 266367) for all large n: every loopless digraph of order n ≥ 2^(20·10^2100) with at most 2n−4 arcs packs with itself, so f_D(n) = 2n−4; exhaustive check that f_D(n) = 2n−4 for 4 ≤ n ≤ 9. | Theorem 1 on paper (hand-checked, two referee reviews), not formalised; census by two programs with no shared code; finite steps by two programs; 16 planted errors rejected. |
| [Rational shears that do not generate free semigroups](rational-shears/) | Paper | Preprint, 22 December 2026. Not peer reviewed. Partial answer to Guyot's question (Cassaigne-Nicolas 2012, Open question 9): the semigroup generated by [[1, λ], [0, 1]] and [[1, 0], [λ, 1]] is not free for λ = 3/q, every q > 3 prime to 3 (Brenner and Charnow's 1978 question), and for every λ in (0, 1) with numerator at most 8; density of four-run relations; no relation with at most four runs at (q − 1)/q, q ≥ 7 prime. Guyot's question remains open. | Lean for Theorems A and D and Section 3 (v4.36.0, standard axioms, 18 mutants rejected); certificates for numerators 5 to 12 checked by two programs with no shared code, 18 planted errors rejected; Theorem C not formalised. |
| [Two conjectures of Alanazi and Saikia on restricted overpartitions modulo powers of 7 and 13](restricted-overpartitions/) | Paper | Preprint, 22 December 2026. Not peer reviewed. Proves Conjectures 7.1 and 7.2 of arXiv:2612.27900: 13^k divides P_{13,2}(4·13^k·m − 1) and 7^(1+⌊k/2⌋) divides P_{7,4}(4·7^k·m − 1) for all k, m ≥ 1, and neither exponent can be raised. | Computer-assisted: two programs for the congruences, one for the exactness (tested on 200 direct values), 14 planted errors rejected; Lean for the last part of the first theorem only (v4.36.0, standard axioms, 10 mutants rejected). |
| [Cubic bipartite graphs of girth at least 336 split into three dominating sets](cubic-domatic-girth-336/) | Paper | Preprint, 21 December 2026. Not peer reviewed. Partial result on Kostochka's conjecture (Henning, GTFOC1 Ch. 15, Conj. 4): every cubic bipartite graph of girth at least 336, and every cubic graph with a perfect matching and girth at least 337, has domatic number 3. | Lean full (v4.36.0, standard axioms, exact failure probability checked by the kernel, 15 mutants rejected); independent exact Python recheck, 6 mutants rejected. |
| [Universal exponents for corner percolation with biased line labels](corner-biased-exponents/) | Paper | Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 16 December 2026). Not peer reviewed. Biased line labels, possibly unequal in the two directions, keep Pete's exponents (5−√17)/4 for the diameter tail and (1+√17)/4 for the mean length at exact diameter (Ann. Probab. 2008, Section 7). For a common bias other than 1/2, Zixuan He (Zenodo, 14 December 2026, removed 18 December) reported first that the leading coefficient at exact height does not vanish; Pete proved the fair case; v2 cites He and v3 states both credits precisely. | Lean full (v4.34.0, 207 modules, standard axioms, 8 mutants rejected); SymPy check of the finite cases. |
| [A sharp genus bound for pairwise intersecting graph arrangements](genus-graph-arrangements/) | Paper | Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 15 December 2026). Not peer reviewed. Genus at least h of a pairwise intersecting arrangement is witnessed by 4h members, sharply; removes the distinguished member from the 4g+5 theorem of Colin de Verdière et al. | Lean full in the finite rotation model (v4.36.0, standard axioms, kernel replay, 7 mutants rejected); Python and z3 checks. |
| [Tighter bounds for symmetric rendezvous on four locations](fokkink-rendezvous-k4/) | Paper | Preprint, 17 December 2026. Not peer reviewed. Partial progress: 3.5211299 ≤ M4 < 3.5569284 for the symmetric rendezvous value on four locations (Du: 3.520020, 3.562128), with ceilings on Du's certificate method. | Two independent exact-arithmetic checks of every bound; 8 mutants rejected by the independent lower-bound check. |
| [The Sperner property of ordered set partitions](ordered-partitions-sperner/) | Paper | Preprint, 15 December 2026. Not peer reviewed. Answers MO 515645 (Rossi): the face poset of the permutohedron is Sperner; adjacent levels have matchings saturating the smaller level. | Lean full (v4.34.0, standard axioms, 4 mutants rejected); rational-arithmetic check of the small cases. |
| [Every k-path Hamiltonian graph is (k−1)-path Hamiltonian](k-path-hamiltonian-graphs/) | Paper | Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 20 December 2026). Not peer reviewed. An alternative, Lean-checked proof (for 3 ≤ k ≤ n − 1) of the answer to Zhang's Problem 3.1 (Graph Theory: Favorite Conjectures and Open Problems 1, 2016): if every path on k vertices lies on a Hamiltonian cycle, so does every path on k − 1 vertices. The answer already follows from T. D. Parsons, J. Graph Theory 2 (1978); v1 missed this and claimed an open problem. The proof uses an extension lemma (slide, then append or rotate). | Lean full for 3 ≤ k ≤ n − 1 (standard axioms, 7 mutants rejected); exhaustive check of all connected graphs to 10 vertices, independent recheck to 8. |
| [Optimal Searcher strategies of quadratic support for two hidden objects among boxes with two search times](box-search-quadratic-support/) | Paper | Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 18 December 2026). Not peer reviewed. Answers Lidbetter's question (2025) for two hidden objects and two search times, each on m boxes: an explicit optimal Searcher mixing at most 6m(m − 1) orders when m is a prime power, at most n² orders when 2m + 1 is prime, and 440 and 312 orders for m = 10 and 12, against Lidbetter's C(n,2)(n − 2)!; the second rests on a footrule identity of Wang, Xiao and Xu (2018) for folded multiplier maps, given a new proof. | Lean 4 for both theorems, from the game and Lidbetter's criterion (standard axioms only; 20 mutants rejected); an independent exact end-to-end checker sharing no code; exact checks of the word probabilities, the value, the footrule identity for primes 5 to 397 and the table of words for m ≤ 29; the checks refuse python -O. |
| [Ruckle's accumulation game conjecture holds when n − k ≤ 6](ruckle-accumulation-games/) | Paper | Preprint v1, 18 December 2026. Not peer reviewed. The Kikuta–Ruckle conjecture (equivalently Leong, Dimakis and Ho's conjecture on symmetric storage allocations) holds for all n and all budgets when at most six locations are removed: MMS settles n ≥ 4r (n ≥ 20 for r = 6), and the finite band below is closed step by step. | No Lean; computer-assisted: 74 branch-and-bound certificates, each accepted in exact arithmetic by two checkers that share no code; 36 corrupted certificates rejected; step tables recomputed independently. |
| [A direct proof of Wilf's identity for permutations without long increasing subsequences](wilf-identity-involutions/) | Paper | Preprint v1, 18 December 2026; not peer reviewed; new proof of a known result (Wilf 1992 asked for a combinatorial proof of his even-k identity relating permutations and involutions with no long increasing subsequence; Bóna 2022 records it as open; given here by one explicit sign-reversing involution on two teams of walkers beside a wall, with a parity rule on closed curves); Zenodo doi:10.5281/zenodo.25386693 | Lean (the whole argument, including Robinson–Schensted insertion, Schensted's theorem and the count of permutations; the one quoted fact is that involutions with no long increasing and no long decreasing subsequence are equinumerous; standard axioms only; 51 mutants rejected); exhaustive check of the involution on 2,855,220 histories and an independent cold check sharing no code |
| [Optimal picking orders for any number of agents under Borda scoring](round-robin-borda/) | Paper | Preprint v2, 17 December 2026 (v1: 16 December 2026). Not peer reviewed. Under independent uniform rankings and sincere play, exactly the prefixes of repeated permutations maximise expected total Borda welfare, answering Bouveret and Lang's question for any number of agents. [Zenodo](https://doi.org/10.5281/zenodo.25331230) | Lean 4 for the Borda theorem, including the profile average and converse; 8 Lean mutants rejected. Exact enumeration, independent rank-deletion and direct-play checks. Section 4 has paper proofs. |
| [A simple 22-sided polygon with two mutually invisible interior points](simple-22gon-invisible-points/) | Note | Preprint v1, 14 December 2026; not peer reviewed; open problem solved (Tokarsky 1995, asked again by de Winter and Tokarsky 2026: can a simple polygon with fewer than 24 sides have two mutually invisible interior points? Yes: a simple 22-gon of 15 unit squares, three reflected copies of a five-square tile, in which light passes through four tile corners; whether fewer than 22 is possible stays open; Monteil's unpublished 22-sided example, reported by Wolecki, credited); Zenodo doi:10.5281/zenodo.25191809 | No Lean; proof by hand, checked line by line by a second model and refereed with one fix round checked; every finite datum of the note read from the TeX and checked exactly, 18 mutants planted in the TeX all rejected; exact ray trace over 368 directions as a cross-check |
| [Root multiplicities of hypothetical Casas-Alvero counterexamples: degree twenty and the degrees 8p^a](casas-alvero-degree-twenty/) | Paper | Preprint v1, 13 December 2026; not peer reviewed; new partial results (Casas-Alvero conjecture, 2001, open; smallest open degree 20: every root of a degree-20 counterexample has multiplicity M ≤ 6, improving Massri's 10; M ≤ d − GQ for every prime power Q exactly dividing d with explicit G, the row r = 1 credited to Shen and G = 1 to Castryck-Laterveer-Ounaïes; M ≤ d/2 in degrees 8p^a outside fourteen primes, overlapping Yan et al.'s degree-eight bad-prime computation, credited); Zenodo doi:10.5281/zenodo.25166146 | No Lean; computer-assisted: 26 Checks each computed by two implementations sharing no code (Singular/FGLM and msolve/FLINT), 19 mutation suites with 36 mutants all rejected; hand arguments re-derived by a second model; refereed and four fix rounds checked |
| [No five-reflective complex analytic planar billiards, and Ivrii's conjecture for period five](ivrii-period-five/) | Paper | Preprint v1.1, 13 December 2026 (v1: 13 December 2026); not peer reviewed; open problem solved (Glutsyuk's Conjecture A for k = 5, J. Dyn. Control Syst. 20 (2014): no 5-reflective complex analytic planar billiard, first for five mirrors of which two are algebraic with no condition at the isotropic points, so circles included, then for all analytic mirrors; hence Ivrii's conjecture for period five on planar tables bounded by finitely many real-analytic arcs, and with Fierobe's smooth-to-analytic reduction (thesis 2021, Thm 3.40, credited) by finitely many C^∞ arcs); Zenodo doi:10.5281/zenodo.25166118 (v1: 10.5281/zenodo.25164791) | No Lean (the analytic geometry needed is not in Mathlib); proofs by hand, each re-derived by a second model, cold-checked and refereed twice; symbolic and numerical checks, some asserting their conclusions, all compared with saved outputs |
| [Tuza's conjecture for graphs with an independent set meeting every triangle](tuza-independent-transversal/) | Paper | Preprint v1, 13 December 2026 (folder v2, 17 December 2026: Lean added); not peer reviewed; new partial results (Tuza 1981, τ ≤ 2ν: true whenever an independent set S meets every triangle and every vertex outside S has at most four neighbours in S, or at most three neighbours sharing two vertices of S with it, so whenever |S| ≤ 4 with no condition on the triangle-free rest; a criterion through matching-complex connectivity, a reserved-triangle refinement covering the 13-vertex cubic-residue circulant, and a peeling rule for neighbourhoods overlapping along a forest; τ ≤ 8ν/3 for this class was known from Wang, credited); Zenodo doi:10.5281/zenodo.25337911 | Lean (Theorem 1.1 and Corollary 1.2 with no extra hypotheses; standard axioms only; 4 mutants); proofs by hand, each re-derived by a second model and refereed; independent programs for the order-11 case, the circulant's homology and the proof constructions, with logs and two mutation checks |
| [Inscribed rectangles at the quadratic variation threshold and on distorted spirals](inscribed-rectangles-distorted-spirals/) | Paper | Preprint v1, 13 December 2026; not peer reviewed; new partial results (Toeplitz 1911, the rectangular peg problem for every shape: Jordan curves whose disjoint subarcs have convex hulls of bounded total area, in particular finite 2-variation, are Liouville regular, as are curves whose short arcs satisfy diam ≤ C d^α with α > 1/3, with a curve of this kind that none of the earlier sufficient conditions for Liouville regularity (rectifiability, local monotonicity, finite p-variation for p < 2, the variation and conformal criteria of Asano and Ike) covers in any bi-Lipschitz frame; every tail of a monotone spiral with no exponential upper bound contains rectangles of every shape (for squares under the stronger hypothesis ∫r² = ∞ this appeared earlier in AI-written notes, credited), and so does every bi-Lipschitz image of a spiral with a scaling limit, or with r(t+1)/r(t) → 1 and Σr(j)^p = ∞ for some p, including images that are not Liouville regular); Zenodo doi:10.5281/zenodo.25151837 | Lean 4 for the algebraic and elementary steps (rectangle identities, Jacobian, the determinant identity and matrix facts of the rigidity step, midpoint lemma, the arithmetic of the twisted-disc, monotone-spiral and summation steps), standard axioms only, 17 mutants; topological and analytic steps by hand, every proof checked step by step by two models; identities and examples rechecked in Python and Wolfram sharing no code, 5 mutants |
| [Two-row monomial immanants are nonnegative on TP₂ matrices](stembridge-two-row-tp2-all-n/) | Paper | Preprint v1, 13 December 2026; not peer reviewed; open problem solved (Stembridge, Canad. J. Math. 44 (1992), Question 2.9, for two-row shapes: φ^λ[A] ≥ 0 on TP₂ for every λ with at most two rows); Hexagon 2612.01525; Zenodo doi:10.5281/zenodo.25151240 | Lean 4: the theorem for a > b ≥ 2 and the marked inequality for every a > b ≥ 1, standard axioms only, 13 planted false statements rejected; two independently written exhaustive audits (n ≤ 8 and n ≤ 9), 8 planted errors caught |
| [Proofs of four conjectural series of Zhi-Wei Sun for 1/π](sun-series-one-over-pi/) | Paper | Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 13 December 2026); not peer reviewed; open problems solved (Sun, MathOverflow 369569 and Colloq. Math. 173 (2023), Conj. 5.1, and Nanjing Univ. J. Math. Biquarterly 31 (2014), Conj. 4.4; listed as open by van Hoeij–Tsai–Ye, arXiv:2410.19289, §4: the four series Σ(αn+β)C(2n,n)F_n(x)t^n for (x,t) = (−324,−1/1728), (−20,−1/160), (−324,1/2160), (486,1/3645), via rational curves in the (4xt, 4t) plane on which the generating function is a symmetric square parametrised by eta quotients of level 30 and 10, and complex multiplication points; Y. Park gave a Lean proof of the 90/π series by the same route earlier, Zenodo doi:10.5281/zenodo.24869158, and of the other three after v1, doi:10.5281/zenodo.25322627); Zenodo doi:10.5281/zenodo.25671436 (v3: corrects the attribution of Sun's (5.7)) | No Lean; computer-assisted: exact certificates (SymPy, PARI/GP) for the differential equations, Schwarzian identities and modular equations past their valence and polar bounds; a separate recheck sharing no code, partly exact and partly numerical, ending in 25-digit agreement with Sun's right sides; 28 mutants across three suites |
| [A bijection for the Kreweras–Niederhausen triples of lattice paths (Stanley's Problem 235)](three-paths-bijection/) | Paper | Preprint v1, 13 December 2026 (folder v2, 17 December 2026: Lean added); not peer reviewed; new proof of a known result (the first bijective proof that triples of lattice paths (α, β, γ) to (m, n) with β, γ weakly below α number (m+n+1)!(2m+2n+1)!/((m+1)!(2m+1)!(n+1)!(2n+1)!), Stanley's Bijective Proof Problems, Problem 235, marked [*]: no combinatorial proof known; a cycle-lemma cut, a two-bit exchange and a second cut on a circle give L·f(m,n) = C(L,n)C(2L,2n+1) − C(L,n+1)C(2L,2n), L = m+n+1); Zenodo doi:10.5281/zenodo.25337926 | Lean (Theorem 1 in full: the bijection, the identity and the formula for all m, n; standard axioms only; 5 mutants); forward map checked to be a bijection by a program written from the text (m+n ≤ 6), both compositions by independent programs (m+n ≤ 10, 931,964,002 objects per side); 12 mutants |
| [Fibonacci transitions from lattice fronts in disk-stacking phyllotaxis: a finite guarantee and its breakdown](phyllotaxis-lattice/) | Paper | Preprint v1, 13 December 2026; not peer reviewed; new partial result (Golé–Dumais–Douady, Acta Soc. Bot. Pol. 85 (2016), p. 29, the monotone golden-ratio scenario for regular fronts: from the (1,2) lattice front N monotone Fibonacci transitions occur once h < 10⁻⁸/F_{N+4}, via hyperbolic contact coordinates and an exact label invariant; at h = 2/25, 1/20 and 1/50 the stages provably overlap within 230, 700 and 1430 transitions; at a fixed stage the spread divided by h has several limits); Zenodo doi:10.5281/zenodo.25139583 | No Lean; finite theorem and fixed-stage theorem by hand, checked step by step by two models; breakdown certified in MPFR (768–2048 bits) with explicit error bounds and an automated checker, six runs replayed byte for byte; local formulas checked against Euclidean geometry; independent Euclidean simulator; seed admissibility checked; 29 mutants across six suites |
| [A happy edge is never redrawn in a shortest redrawing sequence](happy-edge-redrawing/) | Paper | Preprint v1, 12 December 2026; not peer reviewed; open problem solved (Goetze–Sommer–Ueckerdt, arXiv:2612.11306v1, Question 4.2, the Happy Edge Property: a redrawing sequence that redraws an edge drawn identically in R and B m times can be replaced by one of length exactly L − m that keeps it fixed and redraws the other edges in the same order, by lifting to the universal cover of the sphere minus the edge's endpoints and one compression of the strip); Zenodo doi:10.5281/zenodo.25134716 | Lean 4 for the analytic and combinatorial core (compression map, covering-lift endpoint lemma, margin, injective modulus-preserving compressed map, step count L − m), standard axioms only, 12 mutants; tameness of plane arcs and the lifts at the poles cited or argued in the paper; proof checked step by step by two models |
| [The regular tetrahedron is the optimal four-point quantiser of the standard Gaussian in ℝ³](gaussian-tetrahedron-quantiser/) | Paper | Preprint v1, 12 December 2026; not peer reviewed; AI-generated; open problem solved (Tarpey, J. Classification 15 (1998), Section 5.1, case p = 3: four points minimising E min |G − c_i|² for G ~ N(0, I₃) form a regular tetrahedron centred at 0 with circumradius 2√3·arccos(−1/3)/π^{3/2}; reduced to a shifted Gaussian mean width inequality, proved for weak fields by a height-dependent Lorentz boost and the four-cap theorem, and for stronger fields by soft-covering bounds) | No Lean; computer-assisted: exact rational arithmetic and interval arithmetic (mpmath, Arb) for 1,018 vertex values and 14 interpolation intervals, and an exact polynomial certificate with 70,200 positive coefficients; independent float rechecks of every certified value in programs sharing no evaluation code |
| [A two-sided K-theoretic transition formula for involution Grothendieck polynomials](involution-grothendieck-transition/) | Paper | Preprint v2, 8 December 2026 (v1: 7 December 2026); not peer reviewed; open problems solved (transition equations for involution Grothendieck polynomials, named as missing by Marberg–Morales–Yu, arXiv:2611.19371, after Conjecture 3.8, and Hamaker–Weigandt, arXiv:2611.34697, Remark 1.2: for every involution and orbit, (1+βx_{j⊕k}) times a weighted sum over K⁻ equals the weighted sum over K⁺, with index sets cut out by rank conditions; a one-sided formula follows; v2 adds a proof of Marberg–Morales–Yu Conjecture 3.8, the bumpless pipe dream formula for involution Grothendieck polynomials); Zenodo doi:10.5281/zenodo.24939477 (all versions) | No Lean; proof checked step by step by two models; exact polynomial identities for all y ∈ I_n, n ≤ 8 (3,984 cases at n = 8), and the transport lemma's ingredients on finite sets in I_9, in two implementations sharing no code; 7 mutants. v2: the bumpless pipe dream formula as exact polynomial identities for every involution up to size 7, and the bijection and its lemmas up to size 8, in two programs sharing no code; 9 mutants |
| [Pang's map is a bijection from reduced symmetric bumpless pipe dreams to fpf-involution pipe dreams](pang-bpd-bijection/) | Paper | Preprint v1, 4 December 2026; not peer reviewed; open problem solved (Pang, MPhil thesis HKUST 2022, Conjecture 5.2.3, the reduced case of Hamaker–Weigandt, arXiv:2611.34697, Problem 7.2: ψ is a bijection from reduced symmetric bumpless pipe dreams of a fixed-point-free involution z onto FD(z); mirrored Gao–Huang moves stay synchronised across the diagonal, and consecutive steps in the same row pop strictly decreasing columns, by a local invariant on the runs of the previous step); Zenodo doi:10.5281/zenodo.24837396 | Lean 4 for everything except two cited results (Hamaker–Marberg–Pawlowski Thm. 3.12 and the equal counts), standard axioms only, 10 mutants; ψ = FD(z) for all n ≤ 10 (20,920 grids) in two implementations sharing no code |
| [A proof of Bhattacharya's positivity conjecture for Hall–Littlewood transition coefficients, and unimodality for hooks](hall-littlewood-three-rows/) | Paper | Preprint v3.1, 13 December 2026 (v3: 12 December 2026; v1, v2: 2 December 2026); not peer reviewed; open problem solved (Bhattacharya–Dai–Hou–Tong, arXiv:2610.41155, Conjecture 1.2: b_{λ,μ}(t+1,t) ∈ Z≥0[t] for all λ, μ, and b_{λ,μ}(1+s+t,t) ∈ Z≥0[s,t], by a modified Jing row-insertion operator that is positive by Kirillov's Pieri rule and a correction series (1−x)(1−tx)/(1−qx) with vanishing x-coefficient at q = t+1); v3 adds unimodality of b_{λ,μ}(t+1,t) for every hook λ, via a theorem that W(1+t) is log-concave when W ≥ 0 has all roots on the unit circle; v3.1 adds Lean for Lemma 7.4, Theorem 7.2 and Corollary 7.3; v1 proved columns with at most three rows; Zenodo doi:10.5281/zenodo.25153381 | Lean for Lemma 7.4, Theorem 7.2 and Corollary 7.3 (no sorry, standard axioms, 11 + 4 mutants); the rest by hand, proof checked step by step by two models; the recursion against exact charge-statistic data for all pairs with \|μ\| ≤ 14 (41,073) and, in a second implementation, \|μ\| ≤ 15 (72,049); 9 mutants; Section 7: the finite part (46,866 residuals, degree ≤ 239) exact in two independent implementations, 18 mutants |
| [Two-row monomial immanants on TP₂ matrices: all cases with n ≤ 8, rank two, and the rank-one layer](stembridge-two-row-tp2/) | Paper | Preprint v1, 2 December 2026; not peer reviewed; new partial result (Stembridge, Canad. J. Math. 44 (1992), Question 2.9: φ^λ[A] ≥ 0 on TP₂ for every two-row λ with n ≤ 8, for every matrix of rank at most two, and the degree-b layer of a TP₂ parametrisation; general two-row case open); Zenodo doi:10.5281/zenodo.24756558 | No Lean; certified computation: coefficientwise positivity certificates (to 5.6 million nodes) accepted by two independent checkers sharing no code with the search, 10 mutant classes rejected by both |
| [Removing pawns on three rows: the second player wins only on the 3 × 3 board](three-row-pawns/) | Note | Preprint v2, 1 December 2026 (v1: 1 December 2026); not peer reviewed; open problem solved for three rows, computer-assisted (witzar, MathOverflow 186096, 2014: removing pawns from one row or column of an m × n grid, odd × odd open; 3 × n is a second-player win only for n = 3, for odd n ≥ 5 clear the top row from n − 3 columns; eventually periodic P-rule on positions with at most three top-row columns, independent and absorbing by a Z3 Presburger certificate); Zenodo doi:10.5281/zenodo.24719180 (v2; v1 doi:10.5281/zenodo.24701687) | Lean 4 for the key step (P-positions with at most three top-row columns), 3 × 3 and every odd n ≥ 5, not n = 1 or even n (standard axioms only; 11 mutants); Z3 certificate for all parameters, exact solver and independent audit on 93.5 million positions, move-elimination check (11 mutants) |
| [Stanley's averaging procedure on {1, …, n}: the least and the most numbers of moves](stanley-averaging-moves/) | Note | Preprint v1, 30 November 2026; not peer reviewed; open problem solved (Stanley, MathOverflow 373175, 2020: least and most numbers of same-parity averaging moves from {1, …, n}; most (n³−n)/24 for odd n and (n³−4n)/24 for even n via reverse chip-firing, least (n−1)/2 for odd n and 2⌊n/4⌋ for even n; the two-player game for odd n stays open); Zenodo doi:10.5281/zenodo.24698885 | Lean 4 for the whole theorem (16 mutants); exhaustive search to n = 15 and constructions to n = 300, independent programs (9 mutants) |
| [An elementary inequality whose optimal constant depends on the odd rational approximations of π](odd-approximations-of-pi/) | Note | Preprint v1, 30 November 2026; not peer reviewed; new partial result (MathOverflow 354383, 2020: is \|Σ xₖeⁱᵏ\|² ≤ (2 + n/4) Σ xₖ²? The best constant c* is finite iff Σ qᵣ₊₁/qᵣ³ over the odd continued-fraction denominators of 1/(2π) converges, for every irrational rotation; 1.0466327 ≤ c*, and ≤ 1.0466384 for n ≤ 10³⁰⁵⁰; extremal weights and the value 1.0466 found earlier on Math.SE by WimC, Andreas and Lee, the Denjoy–Koksma bound in an answer by the user Conrad); Zenodo doi:10.5281/zenodo.24695898 | Lean 4 for part of the argument (reformulation, Fourier expansion, upper and lower bounds, failure criterion; 41 mutants); 3000-term interval certificate with an independent Arb recheck (7 mutants) |
| [Narrow misère Dots-and-Boxes: the first player completes at most ⌊(n−1)/4⌋ boxes](narrow-misere-dots-and-boxes/) | Note | Preprint v2, 18 December 2026 (v1: 30 November 2026); not peer reviewed; open problem solved (Collette–Demaine–Demaine–Langerman, Games of No Chance 4, 2015, Open Problem: P2 cannot force ⌊(n−1)/3⌋ boxes, answer no for n = 4, 7, 8 and n ≥ 10; P1 completes at most ⌊(n−1)/4⌋, optimal for n ≤ 12, matching lower bound conjectured); Zenodo doi:10.5281/zenodo.25379416 | Lean: Theorem 1 and the Corollary for every n, the game included (standard axioms, 18 mutants rejected); exact solver to n = 12, strategy and potential checked on every P2 turn to n = 10, independent programs (9 mutants) |
| [Matching a richer stack lowers the risk of going out first: the all-in conjecture of Angel and Holmes](all-in-matching-stacks/) | Note | Preprint v1, 30 November 2026; not peer reviewed; open problem solved, computer-assisted (He–Holmes, arXiv:2410.15329, Conjecture 9 of Angel and Holmes: f(x,y,z) > f(y,y,z) for x < y, the first-elimination probability in three-player all-in betting); Zenodo doi:10.5281/zenodo.24681382 | No Lean; analytic bounds for z ≤ 2^-14 and z ≥ 32, exact certificate of 70,373 cells, independent cover and margin checker (6 mutants) |
| [Two questions on Digraph placement: connected realisations and games with one blue vertex](digraph-placement-two-questions/) | Note | Preprint v3, 18 December 2026 (v1: 30 November 2026); not peer reviewed; two open problems solved (Clow–McKay, arXiv:2407.12219, Question 6.6: every value is a strongly connected Digraph placement game, at most one extra vertex for nonzero values; Clow–Davies–McKay, arXiv:2505.06206, Open Problem 5.3: the values with one blue vertex are exactly 0, 2^-j, -m, -m+2^-j and the switches T(a,b,t), with least red counts); Zenodo doi:10.5281/zenodo.25362763 (v3; v2 doi:10.5281/zenodo.24718480; v1 doi:10.5281/zenodo.24681384) | Lean 4 for Lemma 1, Theorem 2 and Theorem 3 in full (connected realisations; the one-blue classification with distinctness, constructions, least red counts and the count) (standard axioms only; 28 mutants); exhaustive checks to 4 reds and 6 vertices, independent raw-form checker (6 mutants) |
| [The nimber *n needs 2n vertices in Digraph placement: a conjecture of Clow and McKay](digraph-placement-nimbers/) | Note | Preprint v2, 1 December 2026 (v1: 30 November 2026); not peer reviewed; open problem solved (Clow–McKay, arXiv:2407.12219 and Int. J. Game Theory (2026), Conjecture 6.4: every Digraph placement game equal to *n has at least n blue and n red vertices, so f(*n) = 2n; via a tempo lemma: P ≤ *m and P ≰ *j with j < m force j + 1 consecutive Left moves); Zenodo doi:10.5281/zenodo.24718202 (v2; v1 doi:10.5281/zenodo.24678335) | Lean 4 for the main results: run lemma, both vertex bounds, construction, f(*n) = 2n (standard axioms only; 11 mutants); three exact programs, two sharing no code with the first; every digraph up to 5 vertices (8 mutants) |
| [The partition strategy is optimal on every star: a booby trap conjecture of Lidbetter and Lin](booby-trap-stars/) | Note | Preprint v2, 1 December 2026 (v1: 29 November 2026); not peer reviewed; open problem solved for stars (Lidbetter–Lin, arXiv:2412.01688 and Oper. Res. (2026), Section 6: the attacker's partition strategy is optimal on every star, with an explicit optimal defender; the tree case remains open); Zenodo doi:10.5281/zenodo.24718770 (v2; v1 doi:10.5281/zenodo.24665282) | Lean 4 for the two guarantees of Theorem 1 (arcs shorter than 1/2; the game over mixed strategies not formalised; standard axioms only; 11 mutants); two exact programs sharing no code (8 mutants) |
| [Equal visits are best: a proof of a patrol conjecture of Mellor, Glazebrook, Lin and Shone](patrol-equal-visits/) | Note | Preprint v2, 1 December 2026 (v1: 29 November 2026); not peer reviewed; open problem solved (Mellor–Glazebrook–Lin–Shone, arXiv:2608.10935, Conjecture 4.3, proved for every m: equal search times and equal gaps minimise the attacker's expected undetected time, so a patrol repeating one Hamiltonian cycle is beaten by a simple cycle; closed-form minimum via a Green's-function kernel); Zenodo doi:10.5281/zenodo.24717922 (v2; v1 doi:10.5281/zenodo.24665198) | Lean 4 for Theorem 1, bound and equality case, with the attacker model as definitions (standard axioms only; 9 mutants); two programs sharing no code, one exact on 227,800 patterns (8 mutants) |
| [Alignment games with two fixed-size choices: the solution for every k](alignment-games-k/) | Note | Preprint v1, 29 November 2026; not peer reviewed; open problem solved (Gerum–Lidbetter, arXiv:2509.04509 and Eur. J. Oper. Res. 335 (2026), Section 5.2, solved for every k: both players use two-level strategies with levels 0 ≤ s ≤ t, value Σ cᵢ xᵢ + k t; the levels are a saddle point of an explicit convex-concave function); Zenodo doi:10.5281/zenodo.24664837 | Lean (existence of the levels via Sion, optimality of the two-level strategies with equal tie splits, pipage rounding, complementation, every n and k; standard axioms only; 8 mutants); two exact programs sharing no code (8 mutants) |
| [The best way to search two boxes: a proof of a conjecture of Bui, Lidbetter and Lin](pure-search-two-boxes/) | Note | Preprint v1, 29 November 2026; not peer reviewed; open problem solved (Bui–Lidbetter–Lin, Eur. J. Oper. Res. 313 (2024), Conjecture 21, proved for every m ≥ 3: the best pure search sequence for two boxes with detection probability (m−1)/m is 1, 2, then (2^(m−1), 1^(m−1)) repeated, unique up to the mirror, with value 2 + 1/(m−1) + (m−1)/(m^m − m)); Zenodo doi:10.5281/zenodo.24661870 | Lean (the whole theorem for every m ≥ 3: budget lemma, value, uniqueness up to the mirror, lower bound and closed form; standard axioms only; 8 mutants); two exact programs sharing no code (8 mutants) |
| [The quiz show bound only gets better: a monotonicity conjecture of Yao, Lidbetter and Baykal-Gürsoy](quiz-show-ratio/) | Note | Preprint v1, 29 November 2026; not peer reviewed; open problem solved (Yao–Lidbetter–Baykal-Gürsoy, arXiv:2607.12867, Section 6.3, proved: in the quiz show game with fixed main and consolation pots, the ratio of the value to the Theorem 4 bound is non-decreasing in the main pot, for every number of questions); Zenodo doi:10.5281/zenodo.24659881 | Lean (for the planar problem: Theorem 4's bound as the support function of the larger polygon, the key lemma and the monotonicity theorem, general n; standard axioms only; 8 mutants); two exact programs sharing no code, one solving the full matrix games (8 mutants) |
| [Searching the easy place last: a counterexample to a conjecture on backjumping in search and rescue games](backjumping-counterexample/) | Note | Preprint v1, 29 November 2026; not peer reviewed; open problem solved (Brethouwer–Fokkink Conjecture 14, arXiv:2312.06622v2, disproved: a five-location completely reducible distribution with all Bayesian factors above one in which no optimal Searcher strategy plays a backjumping search); Zenodo doi:10.5281/zenodo.24657488 | Lean (the distribution, complete reducibility and the forced tree, the Bayesian factors, both optimal strategies and the conclusion; standard axioms only; 8 mutants); two exact programs sharing no code (7 mutants) |
| [Breaking a stick evenly: the greedy assumption is not needed](stick-breaking-uniqueness/) | Note | Preprint v1, 29 November 2026; not peer reviewed; open problem solved (Brethouwer–Buijsrogge–Fokkink, arXiv:2610.05067, Section 5: the De Bruijn–Erdős–Toulmin sequence is the only one with the strict bounds, without the eventually greedy assumption; the ratio bound is not needed); Zenodo doi:10.5281/zenodo.24657485 | Lean (the whole theorem from the two size bounds; standard axioms only; 7 mutants); an exhaustive exact grid search and BET checks by two programs sharing no code (5 mutants) |
| [Exactly four colours for unit-area parallelograms with a prescribed side direction](four-colours-prescribed-side/) | Note | Preprint v1, 29 November 2026; not peer reviewed; new result (in Erdős and Graham's parallelogram problem with one or two prescribed side directions, as in Kovač's Theorem 6, exactly 4 colours are needed: ⌊2xy⌋ mod 4 suffices, and every 3-colouring, measurable or not, has a class with parallelograms of every area); Zenodo doi:10.5281/zenodo.24657543 | Lean (the four-colouring, standard axioms only; the three-colour lower bound from Kneser's theorem as its one hypothesis; 4 mutants); two independent programs sharing no code (exact random and exhaustive grid; 4 mutants) |
| [The Carlitz–Riordan q-Catalan coefficients are eventually unimodal](q-catalan-eventual-unimodality/) | Paper | Preprint v1, 28 November 2026; not peer reviewed; new partial result (the Winston–Kleitman and Stanton conjecture that the number of Dyck paths of semilength n by area is unimodal, proved for all n ≥ n₀; the proofs give no effective bound on n₀, so it remains open for 400 < n < n₀); Zenodo doi:10.5281/zenodo.24626604 | Lean (the characteristic-function bound, its three-lines transfer to the tilted laws, the area-word inequality, the tail and product-law steps, every lemma of the large-area section except the Fourier smoothing lemma, in finite form, positivity, the Jacobi path expansion and the order-theoretic step of the main proof; standard axioms only; 194 mutants); exact rows for n ≤ 400 by two independent programs sharing no code; the analytic core by paper proof, each step line-checked by a second model |
| [Catalan numbers on the slit plane: combinatorial proofs (Stanley's Problems 236–237)](slit-plane-catalan/) | Paper | Preprint v1, 27 November 2026; not peer reviewed; new proofs of known results (combinatorial proofs of six slit-plane walk counts that Stanley's Bijective Proof Problems mark [?], including 4ⁿCₙ walks ending at (0, 1), and 237(b) reduced to 237(a); finite counting proofs, not direct bijections); Zenodo doi:10.5281/zenodo.24572973 | Lean (the stopping-time and binomial identities, the eliminations for 236(a), 236(d), 237(b) and the 237(d) cycle weight; standard axioms only; 9 mutants); two independent programs sharing no code (transfer counts to n = 7, word enumeration and the cycle-sorting bijections; 11 mutants) |
| [A combinatorial count of the commutators equal to a long cycle (Stanley's Problem 84)](long-cycle-commutators/) | Paper | Preprint v2, 28 November 2026 (folder v3, 17 December 2026: hypothesis-free Lean count added; v1: 26 November 2026); not peer reviewed; new proof of a known result (a combinatorial proof that the long cycle is a commutator in 2n·n!/(n+1) ways for odd n, Stanley's Bijective Proof Problems, Problem 84, marked [*]: no combinatorial proof known; the count is EC2 Exercise 7.68(d)); Zenodo doi:10.5281/zenodo.25337931 | Lean (the whole argument after the cited Goupil–Schaeffer proposition, which is its one hypothesis; separately the count with no hypothesis by the classical character route; standard axioms only; 61 mutants); two independent programs sharing no code (brute force to n = 7, enumeration and cycle-type counting to n = 9; 7 mutants) |
| [The description-tree refinement of the Gross–Witten–Wadia numerators](description-tree-refinement/) | Paper | Preprint v1, 26 November 2026; not peer reviewed; open problem solved (Voloshyn's conjecture on OEIS A336110: the unsigned rows count description trees of type (2,2) by leaves plus maximal labels; the conditional interpretation in A401900 follows); Zenodo doi:10.5281/zenodo.24561485 | Lean (the Ω recurrence and its uniqueness, Lemma 2, the quartic identity of the parametrisation; standard axioms only; 10 mutants); exact SymPy certificates for the resultant, the parametrisation and the differential equation; brute force and an independent recheck sharing no code (14 mutants) |
| [Binomial distributions with integer mean are left-loaded](simmons-left-loaded/) | Paper | Preprint v3, 7 December 2026 (v1: 24 November 2026); not peer reviewed; a proof, found independently, of Fokkink-Papavassiliou-Pelekis Conjecture 4.1 (a refinement of Simmons' inequality; MathOverflow 384456), first proved by Y. Zhang on 19 November 2026 by Feldheim's 1941 method; adds strict positivity and the negative binomial case NB(r, 1 − 1/n); Zenodo doi:10.5281/zenodo.24940174 (v3; v2 doi:10.5281/zenodo.24879775, v1 doi:10.5281/zenodo.24505096) | Lean (the binomial theorem in full, with a bridge to the real probabilities; standard axioms only; 14 mutants); exact checks for every n ≤ 400 by two independent programs; Poisson and negative binomial cases by paper proof with symbolic and exact checks |
| [Even splitting in the Rényi–Ulam game: optimal with two lies, not with three or more](renyi-ulam-two-lies/) | Paper | Preprint v2, 24 November 2026 (v1: 24 November 2026); not peer reviewed; open problem settled (Pálvölgyi's 2014 halving conjecture, MathOverflow 165093: proved for two lies, disproved for every e ≥ 3 by an explicit counterexample); Zenodo doi:10.5281/zenodo.24526533 (v2) | Lean (two lies: the argument above depth 15, with the depth-12 base as an explicit hypothesis; three lies: the halving child is not 105-winnable; standard axioms only; 20 mutants); two-lie depths up to 15 by a 645-integer certificate and the three-lie winning strategy by a 2,126-question certificate, each checked by two independent programs |
| [The loop density of biased random hitomezashi patterns](biased-hitomezashi-loops/) | Paper | Preprint v1, 22 November 2026; not peer reviewed; new result (loop density c(p) in closed form for every bias p, extending Defant and Kravitz's p = 1/2; the fair coin is the unique minimum; closed form for two biases); Zenodo doi:10.5281/zenodo.24448300 | Lean (label lemmas, continuant identities and the evaluation of the density series; standard axioms only; 15 mutants); remaining steps by paper proof with exhaustive 7 × 7 enumeration, exact and high-precision checks (12 mutants) |
| [Genus-one curves of low degree on the surface of three-by-three magic squares of squares](magic-squares-genus-one/) | Paper | Preprint v1, 22 November 2026; not peer reviewed; new partial result (Auel-Singer surface, arXiv 2609.09351: the only curves of geometric genus one and degree at most six are the sixteen known quartics; degree seven reduced to 110 of 8280 configurations, open); Zenodo doi:10.5281/zenodo.24441957 | Every exclusion recomputed by two independently written implementations; certificates, checked by separate code, for all 2168 group-law exclusions and the last 202 degree-six tables; two independent enumerations; the whole chain regenerates from nothing and every count in the paper is asserted (11 mutants); degree-seven residue exclusions confirmed by Gröbner bases in Singular; no Lean |
| [Double eigenvalues of cycles weighted by the Fibonacci word](fibonacci-cycle-eigenvalues/) | Paper | Preprint v2, 1 December 2026 (v1: 21 November 2026); not peer reviewed; main part of Foltz's conjecture (OEIS A401899) settled for all positive weights a ≠ b, and the eigenvalue-1 case of its second part; Zenodo doi:10.5281/zenodo.24718634 (v2; v1 doi:10.5281/zenodo.24419102) | Certified computation: exact gcds over Q[λ] (python-flint), an independent recheck from the Laplacian matrices, 11 mutants; Lean 4 for the transfer-matrix steps (Theorem 1.1 and the n < 610 bound in transfer form, not Lemmas 2.1-2.2 or the finite check; standard axioms only; 12 mutants) |
| [Triangular and pentagonal chains: 1, ..., n in a row with every neighbouring sum triangular](triangular-pentagonal-chains/) | Paper | Preprint v1, 20 November 2026; not peer reviewed; solved (Berlekamp and Guy, Crux Math. 46(8), 2020, p. 343: triangular chains for n = 2 and all n ≥ 9, necklaces for all n ≥ 12 except 14; and their pentagonal conjecture, chains n ≥ 4, necklaces n ≥ 9); Zenodo doi:10.5281/zenodo.24397796 | Lean (the induction, all 98 stitching arrangements and the small cases; existence halves conditional on the base chains; standard axioms only; 12 + 10 mutants); base chains and arrangements regenerate byte-identical and are checked by an independent program (16 + 12 mutants); nonexistence for small n by two different exhaustive searches |
| [Cigler's Hankel determinants of path generating functions do not depend on the horizontal weight](cigler-hankel-paths/) | Paper | Preprint v1, 18 November 2026; not peer reviewed; solved (MO 456683 and arXiv 2309.15557, p. 5, Cigler: $`D_{k,n}(x,c) = \det H_{k,n}(x)`$ for all k, n; independence of c is classical (Layman 2001, Spivey-Steil 2006); the quadratic recurrence (18) was open at release, since proved by Yu, arXiv:2611.27575, and Sun, arXiv:2611.27755, both citing this preprint); Zenodo doi:10.5281/zenodo.24353081 | Lean (Theorem 1 and every lemma, over any commutative ring, H verbatim from the question; standard axioms only; 66 mutants); independent integer check for k ≤ 5, n < 22 (5 implementation mutants) and symbolic step checks |
| [Non-nested matchings in ordered graphs: the cases k = 3 and k = 4](nonnested-matchings/) | Note | Preprint v2, 26 November 2026 (v1: 25 November 2026); not peer reviewed; open problem solved (Barát, Freschi and Tóth, arXiv:2512.15461, Conjecture 2.6: f₃(n) = f*₃(n) = 2n for n ≥ 6, f₄(n) = 3n for n ≥ 8, and the strong form disproved for k = 4, f*₄(n) ≥ 3n + 1 for n ≥ 9; with de Castro the conjecture is decided for every k); Zenodo doi:10.5281/zenodo.24547648 (v2; v1 doi:10.5281/zenodo.24543565) | Lean (Theorems 1 and 2, and the window lemmas, exceptional arrangement and counting step of Theorem 3, with Capoyleas–Pach and Pilaud–Santos as stated hypotheses; standard axioms only; 20 mutants); every computation by two programs sharing no code (13 mutants) |
| [The superdiagonals of the Mahonian triangle](mahonian-superdiagonals/) | Note | Preprint v2, 17 December 2026 (v2: direct proof of Lemma 3, fully formalised; v1: 25 November 2026); not peer reviewed; solved (Claesson, Franklín and Steingrímsson, Electron. J. Combin. 30(4) (2023), Conjecture 15: $`x^i S_{-i} = S_0 C^{-i} + P_i/(1-x)^i`$ with $`P_i`$ of degree 3i − 2), with Pᵢ explicit and leading term $`(-1)^i x^{3i-2}`$; Zenodo doi:10.5281/zenodo.25337937 | Lean (Lemmas 2, 3 and 4, Theorem 1 with explicit Pᵢ and its degree, no hypotheses; standard axioms only; 14 mutants); explicit formula checked against the Mahonian numbers by two programs sharing no code (10 mutants) |
| [Discretising a Frank copula can inflate linear correlation](frank-copula-inflation/) | Note | Preprint v1, 24 November 2026; not peer reviewed; disproved (Barbiero, Adv. Data Anal. Classif. 2026, doi:10.1007/s11634-026-00709-1: discretising a Frank copula latent pair cannot inflate linear correlation; false for every nonzero parameter, with a certified fifteen-category example at Spearman's rho 0.8602); Zenodo doi:10.5281/zenodo.24497009 | Lean (closed-form regression, its non-affinity for every θ ≠ 0, the first-variation lemma, moments of ordinal scores; standard axioms only; 9 mutants); the example certified by two interval-arithmetic programs sharing no code |
| [A tree of given segment sequence whose remoteness minimisers all have three branch vertices](remoteness-three-branch-trees/) | Note | Preprint v1, 23 November 2026; not peer reviewed; disproved (Allie, du Preez, Hefty and Mafunda, arXiv 2611.27685, Conjecture 4.4: for D = (53, 23, 21, 9, 9, 9, 1^6) and its multiples every remoteness minimiser has three branch vertices), with the conjecture proved for D = (L, p, h, ..., h); Zenodo doi:10.5281/zenodo.24483605 | Lean (on Mathlib graph distance for path-with-pendants trees: T has maximum transmission 5962, every starlike or two-branch D-tree at least 5971, branch-vertex counts; Lemmas 3.2, 4.2, 4.3; standard axioms only; 10 mutants); minimality over all 42 skeletons x 110,880 assignments by two programs sharing no code, and breadth-first search on the explicit trees |
| [The moment of capture in a quadratic recurrence modulo 3](moment-of-capture/) | Note | Preprint v2, 7 December 2026 (v1: 18 November 2026); not peer reviewed; known (Finch, arXiv 2610.34300, Conjecture 23: z − μ = 6 for every k ≥ 3 with a capture point, false for k = 2; first proved by A. Shostka, 16 November 2026, the k = 2 exception first by the Omega Institute; this proof found independently, v2 credits them); Zenodo doi:10.5281/zenodo.24953171 | Lean (Theorem 1 for k ≥ 6 and the k = 2 counterexample; standard axioms only; 6 mutants); every proof step computed for all capturing k ≤ 60 (8 mutants), z − μ = 6 for 31 more k in 61..140, and an independent C++/Python check sharing no code |
| [Fences do not maximise orbits of linear extensions](fences-orbit-maximisers/) | Note | Preprint v3, 28 December 2026 (v1: 23 October); not peer reviewed; solved, computer-assisted (MO 516140, Stanley: g(n) and every maximiser for n ≤ 11 and n = 13, where a union of fences wins; for n = 12 and every n ≥ 14 no maximiser is a union of fences, via a seven- or eight-element component beside a fence union and Graham's construction); Zenodo doi:10.5281/zenodo.24365602 (all versions) | Lean (Lemma 1, Proposition 2, Graham's lemma and Theorem 2 for n ≥ 181; the n = 8 counts; Theorem 3 with its enumerations as a hypothesis; standard axioms only; 91 mutants); two independent enumerations at n = 12 and 13; exhaustive search over all 46,749,427 posets at n = 11 with a Sage cross-check for n ≤ 8; exact fence-union comparison for n ≤ 200 by two programs sharing no code |
| [The Frobenius number of Dao's cyclic semigroups](dao-cyclic-frobenius/) | Note | Preprint v2, 18 November 2026 (v1: 23 October); not peer reviewed; n = 3 due to Herzog-Hibi-Stamate; Zenodo doi:10.5281/zenodo.24353723; solved (MO 292507: F = (n − 1)(a₁⋯aₙ − 1) for every coprime list; with Goto–Kien–Matsuoka–Truong Thm 1.2 it gives, for n ≥ 3 and minimal generators, pseudo-Frobenius numbers N, …, (n − 1)N and a determinantal presentation) | Lean (Theorem 1 and its steps: carry and sum identities, gcd(xₙ, N) = 1, the parts of the mixed-radix lemma used, carrying up and down, and the example; standard axioms only; 14 mutants); brute force on 2,379 coprime lists with an independent shortest-path recheck |
| [A periodic twelve-fold tiling by the Spectre](spectre-twelve-fold/) | Note | Preprint v2, 20 November 2026 (v1: 20 October); not peer reviewed; solved (MO 516016: the Spectre admits a periodic 12-fold tiling; whether 1 < n < 12 is possible is open) | Lean for the straight Spectre (triangle shadows, the lattice cancellation argument, count times covolume, kernel certificates for the 1944 triangle edges and the curved-edge records, constant 12; standard axioms only; 12 mutants); curved case by the same certificate, its Jordan step not formalised; exact integer verifier; independent random-point recount |
| [Irregularity versus growth rate in disk-stacking phyllotaxis](phyllotaxis-irregularity/) | Paper | Preprint v3, 21 November 2026 (v1: 20 October; Zenodo doi:10.5281/zenodo.24421825); not peer reviewed (a specialist's review is owed); partial progress on the Golé–Dumais–Douady 2016 conjecture (it fails in its initial Fibonacci form; delayed breakdown is Conjecture C) | Lean (threshold law and limiting tilings, the static notch lemmas and pentagon-first clearances, apex branch via the implicit function theorem, rhombus and triangle first-order steps, pass balance and sweep, the frozen-shape Proposition 5.2; standard axioms only; 63 mutants); periodic first-disk argument and uniform remainders by hand; candidate tables exact and interval-certified; two independent simulators agree disk for disk; 141-case independent nonlinear check |
| [A determinant dichotomy for quadratic zero-one systems](steady-state-dichotomy/) | Paper | Preprint v3, 20 November 2026 (v1: 20 October); not peer reviewed; partial progress on Tang and Zhang's question (the dichotomy for the strict class; whether five states need eight zero-one reactions is open) | Lean (both extreme examples: mass-action systems as transcribed from the reaction lists, Jacobian partials, exactly four and exactly five positive steady states in rational intervals with determinant signs; standard axioms only; 21 mutants); the dichotomy by hand from standard degree theory; exact rational verifier with root certificates and Routh–Hurwitz stability counts; independent SymPy recheck (37 checks) |
| [When a product state stays a product state](product-state-trajectories/) | Paper | Preprint v2, 22 November 2026 (v1: 20 October 2026); not peer reviewed; Zenodo doi:10.5281/zenodo.24448298; solved (Physics SE 816017: a constant local generator always exists), with the constant-entanglement counterexample and the maximally entangled two-qubit case | Lean (the exponential-sum core: frequency lattice, Dedekind, rank-one factorisation over a GCD domain, the grading argument, Theorem 4; Section 6: constant-modulus lemma, so(4) splitting, Theorem 10, the Heisenberg example with Mathlib's matrix exponential; standard axioms only; 26 mutants); spectral decomposition and final assembly by hand; exact checks of the construction (including the local generators) and the example (7 mutants) |
| [Common quartets of several phylogenetic trees: h(3) = 14 and exponential bounds for h(k)](common-quartets/) | Paper | Preprint v2, 20 November 2026 (v1: 20 October); not peer reviewed; solved (Snir and Yuster's h(3)), with 2^k + 2 ≤ h(k) ≤ 2·3^(k−1) + 1 and h(4) ≥ 22 (general and h(4) bounds since improved by later work) | Lean (the cell lemma and the iteration for split systems, the caterpillar family for every k, both 13-leaf examples by decide; standard axioms only; 17 mutants); h(3) ≤ 14 by exhaustive SAT over 135 shapes with LRAT proofs checked by lrat-check; independent recheck of every example from the .tex |
| [Precarious necklaces](precarious-necklaces/) | Note | Preprint, 20 October 2026; not peer reviewed; solved (Weiss's question, with the closed form for keeping any s of k colours) | Lean (every step: rotations and proper powers, the two-letter projection lemma, both constructions for all k and s, the lower bound, Theorems 1 and 2, the every-deletion remark; standard axioms only; 39 mutants); constructions for k ≤ 7, Table 1 and exhaustive small minima by an independent recheck |
| [Every number except three is the path count of a best-connected pair](every-path-count-but-three/) | Note | Preprint, 12 October 2026; not peer reviewed; solved (the impossibility of 3 is proved by hand) | Lean (path generator proved exact, transfer along embeddings, at most one interior new vertex, the affine count N_b + (a − b)T, the four families for every a, the small graphs, the final theorem for simple graphs; standard axioms only); exact affine check in Python with brute force to a = 9; independent plain-Python recheck |
| [Cycles of length 2^n − 2 in the binary de Bruijn graph](debruijn-cycles-two-short/) | Note | Preprint, 12 October 2026; not peer reviewed; solved, correcting the formula printed in the 1982 survey | Lean (balanced two-edge deletions, Laplacian of each deletion, exact mixing P^m = J/2^m, the inverse, the determinant identity, return probabilities, closed forms; standard axioms only); BEST theorem, matrix-tree theorem and the de Bruijn count quoted; cycles enumerated for n ≤ 5 and exact determinants for n ≤ 11 by two independent programs |
| [Sixteen words cover all 15-bit strings](sixteen-words/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (H(15,5) ≤ 16 improves 17; the rate α is open) | Lean (block lemma, H submultiplicative, Fekete limit via Mathlib, α ≤ 16^(1/15) from a 16-word cover, numerical bounds; standard axioms only); the cover checked by two independent programs; symmetric optimum by two solvers and a drat-trim-verified DRAT proof |
| [Raising the apex raises the Gaussian centroid](raising-the-apex/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (oblique and general nested cases open) | Lean (cone lemma, increments of concave increasing functions, monotone likelihood ratio, Chebyshev's integral inequality and its strict form, mean comparison; standard axioms only); Prékopa's theorem and the Gaussian factorisation quoted; every stated number asserted; independent Monte Carlo recheck including a tetrahedron |
| [Why the sphere beats the ball](why-the-sphere-beats-the-ball/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (the disc's gain unexplained) | Lean (obtuse condition, uniform tail, the three cap integrals for every a ≥ b ≥ c > 0, the formula, P ≤ 1/2 with equality iff a = b, one-centre case, the mixture polynomials; standard axioms only); hat-box theorem and conditioning quoted; cap integrals by quadrature for 43 triples; independent simulation and exact ball integral |
| [Five numbers, many averages](five-numbers-many-averages/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (which lists are solvable is open) | Lean (every step: dyadic weights, affine invariance, the first-hit divisibility, the count of entries at the mean, lower bound for every strategy, explicit k + 3 strategy for every k, integer form, no balanced subset; standard axioms only); every stated number asserted, least moves for k ≤ 6 by complete search; independent integer recheck |
| [Prime squares and half-turns](prime-squares-half-turns/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (quarter-turns and several reflections open) | Lean (the orientation argument in any UFD with an involution and an evaluation, the row and bar lemmas in Z[x][y], Qₚ irreducible with Qₚ(1) = p; standard axioms only); unique factorisation of the Laurent ring and the tiling identity quoted; exhaustive search n ≤ 14 with every quoted number asserted; independent recheck of all p-cell sets for p = 3, 5 and all heptominoes |
| [A broken stick and a Feynman diagram](broken-stick-feynman/) | Note | Preprint, 28 December 2026 (v2); not peer reviewed; exact series, no finite closed form | Theorem 2 (the series) by hand, checked by quadrature of each step and by two independent integrations to 10^-12; Lean for the algebra of Theorem 1 (triangle and tetrahedron, standard axioms only), analytic inputs quoted; numbers compared with the programs, independent recheck |
| [Catching the centroid](catching-the-centroid/) | Note | Preprint v2, 28 December 2026 (v1: 10 October 2026); not peer reviewed; conjecture proved | Search in outward-rounded interval arithmetic for triangles (8 mutants rejected, independent recheck of the enclosures); the reduction to triangles is by hand; Lean covers only the weaker bound 14/27 of version 1 (standard axioms; Grünbaum and Stewart as hypotheses) |
| [A sequence that looks back half way](half-window-sequence/) | Note | Preprint, 10 October 2026; not peer reviewed | Lean (every step: the window identity, the window weights tend to ln 2, boundedness, the contraction, n a(n) → 1/(1 − ln 2); standard axioms only); exact checks with three false variants; the rate numerical only |
| [Latin squares of small rank](latin-squares-small-rank/) | Note | Preprint, 10 October 2026; not peer reviewed | Lean (the lower bound 1 + 3(n−1)/(n+1) and its strict form for odd n, r(n) ≥ 4 for n ≥ 5, r(4) = 3, r(6) = 4, r(8) = 4; standard axioms only); r(5) = 5 and r(7) = 6 by an exhaustive computation with an exact modular certificate, with a false variant |
| [Permutations with no whole-number averages](good-permutations-mersenne/) | Note | Preprint, 10 October 2026; not peer reviewed | Lean (Bîsceanu's theorem that good forces n = 2^m − 1, with te4's 2-adic congruence; the search reduction; the asker's permutation good iff n is prime; standard axioms only); exhaustive searches n = 7, 15, 31, 63 by two C programs, with a planted error caught |
| [Five from inverse pairs](inverse-pairs-five/) | Note | Preprint v2, 6 December 2026 (v1: 10 October 2026); not peer reviewed | Lean (every step: Weil's bound for Kloosterman sums from Google DeepMind's PaperLib, rectangles via Fourier analysis, staircase, divisor bound, layer-cake identity, full-grid limit, the rate p^(−1/8+ε) and S(p) → 5, unconditionally; standard axioms only); independent C and Python computations with planted errors caught |
| [The easiest dice to tell apart](easiest-dice/) | Note | Preprint, 10 October 2026; not peer reviewed; answers Math.SE 5149864 (equality cases for two rolls partly open) | Lean (every theorem and lemma: the one-roll domination for every k and r, the product step for dice that change from roll to roll, the asker's pair optimal, the equality cases for four faces; standard axioms only); the asker's closed form and the equality cases checked in exact arithmetic; an independent numerical search with a planted error caught |
| [Polyomino rectangles by parity](polyomino-rectangle-parity/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (n = 8, 10, 16 impossible; 9, 11-15 open) | Lean (the checkerboard argument for any pieces and placements: placed imbalance, rectangles with an even side balanced, the mod-4 obstruction; standard axioms only); the totals S(n) by two independent enumerations matching OEIS A000104, A000105, A001168 for n <= 16, with planted errors caught |
| [Coins in a tray](coins-in-a-tray/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (rim-only 5 ≤ n ≤ 1000 and triangulated 5 ≤ n ≤ 16 impossible; general arrangements open) | Lean (the rim angle formula, Niven's classification of rational rim angles, the asker's identity 2α₃ + α₉ = π, the n = 5 overlap, uniqueness of the root quadruple (−1, 2, 2, 3); standard axioms only); exact searches in Python with prime-ideal valuations, a 60-digit cross-check and planted errors caught; splitting theorem (Conway, Radin and Sadun) and Apollonian congruence (Graham et al.) cited |
| [Every taxicab distance once](every-taxicab-distance-once/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (placements for every allowed n ≤ 15; n ≥ 16 open) | Lean (the parity count, n or n − 2 a square, and the eleven-point placement with its colour split; standard axioms only); exact and annealing searches in C, a Python check with planted errors caught |
| [Colour the points, not the plane](colour-the-points/) | Note | Preprint, 10 October 2026; not peer reviewed; answers Math.SE 1381502 (no seven-colour tiling; nine suffice; eight open) | Lean (the thirty-degree lemma, the arithmetic of the tiling bound (1 + √3)², and the counterexample to the 2023 hexagon scheme; standard axioms only); Brunn-Minkowski and isodiametric inequalities cited; a Python check with planted errors caught |
| [Every other residue](every-other-residue/) | Note | Preprint, 10 October 2026; not peer reviewed; answers Math.SE 2060312 | Lean (the matching with sums exactly the residues of parity p, the impossibility of the other parity, and that the sums are never distinct modulo 2^k; standard axioms only); exhaustive checks for k ≤ 3 in Python and C, the recursion on random instances to k = 12, planted errors caught |
| [Four acute faces](four-acute-faces/) | Note | Preprint, October 2026; not peer reviewed; expository proof for MO 498296 (the theorem and method first appeared in a shared ChatGPT conversation, credited) | Lean (the whole theorem: the angle criterion, the threshold, the flip count, Archimedes' theorem, the two pair integrals and P = 1/12 for the uniform measure; standard axioms only); exact rational checks and a Monte Carlo run, planted errors caught |
| [Incomplete open solids by hand](incomplete-open-solids/) | Note | Preprint, 11 October 2026; not peer reviewed; answers MO 508521 (the totals 6, 122, 185 were known by computer, Vejdemo-Johansson 2026; the hand derivations and the octahedron's counts by edge number are new) | Lean (the finite counts: the 24 rotations and their cycle types, the edge-set polynomial, the vertex bounds, every spanning-tree count and its fixed points under each stabiliser, and the sums; standard axioms only); exhaustive Python audits of every intermediate count and an independent direct enumeration, planted errors caught |
| [Bogner's strange operator carries a √2 twist](strange-operator-twist/) | Note | Preprint v2, 25 October 2026 (v1: 11 October); not peer reviewed; the decomposition is Bogner and Reiter's (2012); explains van Straten's puzzle conditionally (twisted integrality at p ≥ 5 given a p-adic Frobenius structure, Hypothesis F, which is open) | Lean (the elementary algebra: the Hadamard recurrence, cₚ ≡ 1 mod p and cₚ⁴ = 4^(p−1), the weight identity, p ∣ binom(2p−2, p−1), the arithmetic at p = 3; standard axioms only; the p-adic theory is not formalised); exact computations: twisted integrality to d = 110, 135 congruences, Frobenius certificates to degree 1000, planted errors caught |
| [The cells of a regular polygon are small](polygon-cells-are-small/) | Note | Preprint, 11 October 2026; not peer reviewed; partial answer to MO 436753 (order 1/n proved, sharp constant open) | Lean (the arithmetic core: the parity lattice of chords along a rational tangent and the odd central cell's trigonometry; standard axioms only; the geometric and analytic estimates are not formalised); independent referee read; side triangles beaten for 9 ≤ n ≤ 60 except five n, certified in ball arithmetic, planted errors caught |
| [Zeta along a semicircle](zeta-along-a-semicircle/) | Note | Preprint, 12 October 2026; not peer reviewed; answers Math.SE 5150160; computer assisted | Lean (the exact reductions: Re(z′/(z − z₀)) = ½ cot(u/2), the splitting of ζ′/ζ, the bound near the start, R(π) = 0, R′ < 0 ⇒ R > 0; standard axioms only); ball-arithmetic enclosures (Arb) for r = 3, 5 (increasing) and r = 7, …, 41 (not monotone), planted errors caught |
| [Critical random discs cover the disc](critical-discs-cover/) | Note | Preprint, 12 October 2026; not peer reviewed; answers MO 458793 conditionally on Zhou's criterion (arXiv:2609.02156, not yet refereed) for the interior; the rim is unconditional | Lean (the analytic core: the lens bound, the lower bound for Zhou's function, the divergence and the rim sliver estimate; standard axioms only; Zhou's and Shepp's theorems and the probability are not formalised); numerical check that the critical quantities level off at c = 1 and drift at c = 0.9 |
| [Binary words with the same characteristic polynomial](binary-word-polynomials/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (805 of 822 coincidence classes to length 22 explained; 17 sporadic open) | Lean (the block-reversal lemma, the interleaving family and Theorem R, the complement identity, the continuant recurrence and the degree facts that cancel λ; standard axioms only); the census by computation: every move confirmed exactly over ℚ(t), an exhaustive soundness check for n ≤ 8, an independent recheck, planted errors caught; the determinant expansion cited |
| [An integral of hyperbolic tangents](tanh-product-integral/) | Note | Preprint, 10 October 2026; not peer reviewed; answers the question (general reduction for odd n with explicit coefficients; conductors explained); closed form of the cotangent character sums open | Lean (the residue constant, the factor identity, the tangent pairings, the full-period and assembled products, the ρ′ symmetry, the inversion rule; standard axioms only); Lemma 2 and the functional equation cited (Montgomery and Vaughan), the Mellin relation from the question; all checked numerically, with an independent period-basis recheck and planted errors caught |
| [Boomerangs in Pólya's orchard](boomerangs-polya-orchard/) | Note | Preprint, 10 October 2026; not peer reviewed; partial progress (4/r − 10 < B(r) ≤ 28/r²; order of growth open) | Lean (the corridor-arc lower bound with its clearance facts, the corridor lemma, the Farey angle estimate, the Minkowski offset, the conditions on ε_m and the three range estimates; standard axioms only); Minkowski's and Pick's theorems cited; arcs certified by exact 60-digit first-contact computation, with an independent dense-sampling recheck and planted errors caught |
| [Labelling binary trees by powers of two](power-two-tree-labels/) | Note | Preprint, 10 October 2026; not peer reviewed | Lean (Theorem 1 (a)-(e): unary root, parity incl. sizes differing by one, Mersenne, one- and two-prefix constructions; tail and primitive-tail lemmas; span bound; standard axioms only); all trees n ≤ 24 by one program (two to 22), root condition n ≤ 22, universal sets n ≤ 21 (two programs to 20); independent Python recheck to n = 12 |
| [Wandering over the divisors of a power of ten](wandering-over-divisors/) | Note | Preprint, 10 October 2026; not peer reviewed | Lean (Lemma 2 and Theorems 3, 5, 7 for every board size: edge sweep, diagonal climb, bottom row, corners, (2,0), (2,2); standard axioms only); Theorem 1 and every table by two independent exhaustive solvers (C and Python) up to 9 × 9, C to 10 × 10 |
| [Even and odd Dyck paths](even-and-odd-dyck-paths/) | Note | Preprint, 10 October 2026; not peer reviewed | Lean (Dyck paths as step lists, valley encoding, partner involution, fixed-word sign, halving and last departures, Theorem 1; standard axioms only); Fürlinger–Hofbauer identity quoted, checked for n ≤ 8; independent recheck |
| [Deleting the powers of four: strictly increasing representation functions](powers-of-four-representations/) | Note | Preprint, 9 October 2026; not peer reviewed | Lean (the coefficient bound, the reduction to three summands, the count of ordered triples, Proposition 1; standard axioms only); Propositions 4 and 5 by hand; direct convolution and an identity check to 10^6, with a false variant |
| [Every unfolding of the six-dimensional cube tiles five-space](cube-unfoldings-tile-space/) | Paper | Preprint, 9 October 2026; not peer reviewed | Lean (the quotient lemmas and the worked five-cube example; standard axioms only); the 9,694 and 502,110 tiling certificates by independent checkers sharing no code with the searches, not in Lean |
| [Seven problems from Erich Friedman's *Math Magic*](math-magic-problems/) | Paper | Preprint v2, 9 October 2026; not peer reviewed | Armies of bishops by an exhaustive count of diagonal labellings; touch cycles by DRUP certificates and an independent Z3 encoding; capture digraphs by two independent solver models (Z3, cvc5) and a simulator; the heptomino and the slab-cube bound by hand, with exact checkers; slab cubes for n = 4, 5, 6 by a solver and an independent solver-free search; prime signatures by exact computation; tournaments by two exact programs. No Lean |
| [Agreement subtrees of balanced trees: the exponent lies between 0.243 and 5/11](balanced-tree-agreement-subtrees/) | Paper | Preprint v3, 24 October 2026 (v1: 9 October); not peer reviewed | Lean (substitution lemma and existence of the exponent, β ≤ 5/11 with an explicit 2048-leaf pair, M(n) ≥ n^0.235 including its certificate, the two-level induction; standard axioms only); the inequality behind n^0.243 by an exact-arithmetic certifier, not in Lean |
| [A zero-sum selection game on matrices](zero-sum-selection-game/) | Paper | Preprint v2, 20 November 2026 (v1: 9 October); not peer reviewed | Lean (rank lemma and dimension theorem for all row lengths and quotas, order-three criterion and distinct-entry classification, two-valued normal form; standard axioms only); 3 × 3 components and the reduction by an independent checker |
| [Random chords of two circles and a third centre](random-chords-two-circles/) | Paper | Preprint v2, 19 November 2026 (v1: 8 October 2026); not peer reviewed | Lean (every proved result: Lemmas 1 to 3, Theorem 4, Corollaries 5 to 8, the remarks; standard axioms only); exact and numerical checkers with false variants |
| [A comparison theorem for the Hofstadter–Conway $10,000 sequence and its alternating variant](hofstadter-conway-comparison/) | Paper | Preprint v2, 19 November 2026 (v1: 8 October); not peer reviewed; solved (MO 366772, Alkan); Zenodo doi:10.5281/zenodo.24366939 | Lean (Theorem 1, the lemmas (Lemma 2.1 for Dyck words), Proposition 4.1 and Corollary 4.2; standard axioms only; 16 mutants); the printed numbers and the tested lemma clauses on all symmetric words to length 34 by an independent checker |
| [Positivity of an alternating sum from random overlaps in C^N](alternating-sum-positivity/) | Paper | Preprint v3, 19 November 2026 (v1: 8 October); not peer reviewed | Lean (Theorem 1, every corollary, Taylor's formula and Hucht's identity; standard axioms only); every identity by an exact checker |
| [Polynomial lemniscates meet in at most 2n₁n₂ − 2 points](polynomial-lemniscates/) | Paper | Preprint v2, 19 November 2026 (v1: 8 October 2026); not peer reviewed | Lean (Theorem 1, Corollaries 2 and 3 and every lemma; standard axioms only); the ten points of the (2,3) example by interval arithmetic and an independent program |
| [Descent sets of a permutation and its inverse: almost every pair occurs](descent-sets-inverse/) | Paper | Preprint v3, 18 November 2026 (v1: 8 October); not peer reviewed; Zenodo doi:10.5281/zenodo.24353519 | Lean (every proved result: Theorems 1.1, 1.2 and 3.6, Lemma 2.1 both ways, Lemma 3.5, Corollary 3.7); every stated number by independent programs |
| [Does the smallest enclosing copy fit? Random points in a convex polygon](smallest-enclosing-copy/) | Paper | Preprint v4, 20 November 2026 (v1: 8 October); not peer reviewed | Lean (every theorem and corollary, and the lemma parts listed in Section 7); numerical values by independent programs |
| [A mex sequence that is not ultimately periodic](mex-sequence-not-periodic/) | Paper | Preprint v3, 18 November 2026 (v1: 8 October); not peer reviewed; solved (Guy E27: not every mex sequence is ultimately periodic); Zenodo doi:10.5281/zenodo.24352863 | Lean (every lemma and theorem, by two routes; standard axioms only; 10 mutants); every quoted number by an exact checker (6 implementation mutants) |
| [Infinitely many integers that are not quotients of zero-free balanced ternary numbers](balanced-ternary-quotients/) | Paper | Preprint v4, 20 November 2026 (v1: 8 October); not peer reviewed; solved (Bai, Meleshko, Riasat and Shallit, Integers 2022: infinitely many exceptions to Selfridge–Lacampagne); Zenodo doi:10.5281/zenodo.24403152 | Lean (Theorems 1.1 and 1.3, non-membership; generated proofs, core Lean); witnesses and finite claims by an exact checker; independent symbolic checker for Theorem 1.1 |
| [Tiling almost-squares with smaller distinct almost-squares](almost-square-tilings/) | Paper | Preprint v4, 19 November 2026 (v1: 8 October); not peer reviewed | Independent checker for the certificate data; Lean (Theorem 1, every lemma, the class data and Table 2; n = 16, 17, 19 by `native_decide`) |
| [Two triangulations that share only their hull](two-triangulations-hull/) | Paper | Preprint v3, 19 November 2026 (v1: 8 October); not peer reviewed; Zenodo doi:10.5281/zenodo.24366552 | Exact checker (3 certificate mutants); exhaustive order-type search to n = 10 with input hashes and expected outputs checked; Lean (Theorem 2 assumes the n = 6 to 8 search; 23 mutants) |
| [Shuffle anti-squares of every even length from 24](shuffle-anti-squares/) | Paper | Preprint v3, 19 November 2026 (v1: 8 October 2026) | Lean (Theorems 2 and 4, Corollary 6, all examples); exhaustive searches each confirmed by a second, independent program |
| [Which orders maximise the span of a chain?](span-maximising-chains/) | Paper | Preprint, 8 October 2026; not peer reviewed | Lean (Theorem 1 and a₄ = 3; standard axioms only); realisation theorem and every witness by exact programs, two written independently |
| [Monotonicity of a ratio of complete homogeneous symmetric polynomials](symmetric-polynomial-ratio/) | Note | Preprint v2, 19 November 2026 (v1: 9 October 2026); not peer reviewed; independent proof of a result first proved by S. Sra (7 October 2026) | Lean (Theorem 1 and the lemmas of its proof; standard axioms only); polynomial identities in exact arithmetic and zero statements numerically by an independent checker |
| [A Hamiltonian cubic graph with no cycle of length n − 1](hamiltonian-cubic-graph/) | Note | Preprint, 9 October 2026; not peer reviewed | Lean (every statement for the 20-vertex graph; the cycle theorem by the counting argument; standard axioms only); exhaustive cycle search by an independent program |
| [The 697 × 611 rectangle needs exactly fourteen squares](squared-rectangle-697x611/) | Note | Preprint v2, 19 November 2026 (v1: 9 October 2026); not peer reviewed | Tiling checked cell by cell; lower bound by complete enumeration of squared rectangles with at most 13 squares, which reproduces every value of OEIS A219158 up to 14 (65,231 rectangles) and catches a mutant. No Lean |
| [A randomized Pascal triangle whose average blows up](randomized-pascal-triangle/) | Note | Preprint v2, 9 October 2026; not peer reviewed | Lean (Theorems 1 and 2 and Lₚ = ∞ for p ≥ 29/125, including the certificate's local inequality checked region by region; standard axioms only); certificate also checked by two independent programs |
| [Six unit sticks and the diameter of a hexagon](unit-hexagon-diameter/) | Note | Preprint v2, 19 November 2026 (v1: 9 October 2026); not peer reviewed | Lean (distance facts, combinatorial invariant, coordinate and sign lemmas, angle counting, sharpness family; standard axioms only); geometric assembly and pocket topology by hand; independent recheck |
| [Counting cycles in a Sylow 2-subgroup](sylow-cycle-polynomials/) | Note | Preprint v2, 18 November 2026 (v1: 9 October); not peer reviewed; Zenodo doi:10.5281/zenodo.24353376 | Lean (the composition lemma in the monic case, both factorizations, coefficient agreement, irreducibility over Q for every n; standard axioms only); cycle counts by listing the group for n ≤ 4; independent recheck |
| [Three tangent circles and a fair coin](tangent-circles-incentre/) | Note | Preprint v2, 19 November 2026 (v1: 9 October 2026); not peer reviewed; completes Dan's reduction | Lean (selected identities and integrals: chords, the integral π, the density integral, the final sum, sphere folding; standard axioms only); probability laws, change of variables and plane geometry by hand; independent recheck |
| [Six circles in a rectangle: a proof by pure geometry](six-circles-rectangle/) | Note | Preprint, 8 October 2026 | Every step checked numerically to 50 digits; Lean, step by step |
| [Nine rectangles of equal perimeter, no two alike, in a square](equal-perimeter-rectangles/) | Note | Preprint, 8 October 2026 | Exact rational enumeration of every type to n = 9 by two independent programs; counts match OEIS A100664 |

Papers and figures are released under [CC BY 4.0](LICENSE-PAPERS), code under the [MIT licence](LICENSE-CODE).
