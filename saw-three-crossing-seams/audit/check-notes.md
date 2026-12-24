# Independent check

Initial inspection with `find . -type f` showed no runcheck.sh or round1/check.cpp. `sh given/replay.sh` exited 2 with `sh: runcheck.sh: No such file or directory`. The optional reflections.py and local.cpp are absent too. Using a new replay/ directory with copies of the supplied source and trial, a replacement include and driver. Nothing numerical imported from the certificate. The include was added during the run. See the comparison at the end.

## Replay setup

Copied triple.cpp, kernel.cpp, collect.py, verify.py, trial48.txt, reference.py and small.py unchanged. The first draft of my include for the two-close case changed the earlier opening, causing a map::at exception on width 3 (replay/aborted.log). Discarded all its data from the run. Corrected the later opening to a close, since the two surviving mates must pair in their original order. Restarted from empty tables with `sh replay/run.sh >replay/run.log 2>&1`. The driver compiles C++17 with assertions and uses four total computational threads for triple (main plus three helpers), then two serial kernel processes at a time. Progress files are replay/tables/progress.log and replay/computations/progress.log. Rerunning the driver resumes. The two source files implementing the missing parts are replay/run.sh and replay/round1/check.cpp.

## Statement and proof audit

The graph is the infinite undirected square lattice, with edges at Manhattan distance one. Walks are ordered from the origin, with no repeated vertex and no quotient by symmetry. The strict claim concerns the limit over positive lengths, not the historical record or a numerical estimate. Auxiliary parameters are integers, widths positive, G positive, 1 <= s <= M, M-s <= D <= M. For the proof use (M,s,D,G)=(17,7,10,48) and x=q/2^64, q=7006564951765643774. The subtractions assume finite sums, not arbitrary positive x. Only the certified x and widths are needed. The strips consist of finite edge sets. Empty rows outside the support do not distinguish configurations. A vector includes top weights via transposition and need not itself be symmetric.

* VALID, growth and bridges. Splitting injects into pairs. The supplied limsup bound and the automatic liminf >= infimum establish the limit. A bridge of width one can be a single vertex after deleting the origin. In concatenation the column sets are disjoint and every join is an east edge. Cutting precisely the singles recovers each ordered list, including its vertical placements after normalization. Occupied columns contribute one x per vertex, exactly one per original step.
* VALID, pairing and (1). The standard planar noninterlacing fact follows from Jordan separation with the free ends extended to a rectangle boundary. A finite acyclic degree-two network has only paths between terminals. Opposite through ends give one path and identical through ends give a detached cycle. Vertical reflection interchanges gaps, so the two allowed type combinations give the factor two even on the diagonal. The first single forces a connected irreducible left block, even in C. Translation is uniquely fixed by joining.
* VALID, (2)-(3). The only relevant information from the prefix is which two of its three contacts are paired and the two gaps. Wiring the lower right pair filters for bottom output. Up to the first single the new block is a reflected F, joined successfully exactly by the pairing test. After that single the rest is C. The first seam in a single-free strip gives K then T. A cycle cannot disappear on later extension. All operators are nonnegative by these partitions, not by formal subtraction. Bounds on A for one strictly positive trial input bound its individual columns.
* VALID, (4)-(5). The first seam in [s,i) partitions exclusions from F_i. If the last increment is h (including h=i for a direct finish), its suffix length r must satisfy M-h < r <= M. Thus the algorithm had more than M columns left just before this increment, and also before every preceding one. No earlier stop or alternative seam is possible. K forbids skipped eligible seams only within its step. Seams before s, ineligible triples and arbitrary suffix seams are harmless. Every joined cut is triple, every piece lacks internal singles and the final pairing gives exactly one self-avoiding path. Width <= M is disjoint. Each term with K^j has j earlier increments then one final increment, hence no multiplicities.
* VALID, (6). With b the monotone sum, b >= V > 0. If the minimum ratio to w were below 1, its positive finite value lambda would be attained. Then b >= V+lambda Kw >= lambda(V+Kw) > lambda w everywhere, impossible. This uses finite dimension, positivity and standard monotone summation (zero coefficients contribute zero even at infinite coordinates). L is positive. No spectral or convergence assumption.
* VALID, strict conclusion. A nonnegative sum > 1 has a finite subsum > 1, still > 1 at some smaller positive t by polynomial continuity. Unique concatenation forces divergence at t by the geometric series. The standard root test would give convergence for t mu < 1, so mu >= 1/t > 1/x. No equality case of the root test is used.

## Program audit

* WRONG as a launch instruction in this folder. The command advertised in proof.md fails because the shell wrapper runcheck.sh is absent. The initially missing C++ include has since been supplied and checked below. The wrapper is unnecessary for the proof.
* VALID, replacement. rankword counts lexicographically earlier completions using D[0][0]=1 and the three possible letters. All entries through length 20 fit even in signed int (each count is at most 3^19 for lengths <=19, at length 20 the closing constraint fixes the last letter, giving the same bound). Reflection reverses the order and swaps brackets, hence is involutive. At a pair of slots with prefix height h, the two single placements share the same suffix. Two opposite nonpaired brackets ')(' disappear. For '((' the first return down one level is preceded by a balanced word, so the blocks enumerate the disjoint possible suffixes and change that first close to an open. For '))' change the later of the two matching opens to a close and assign the source to this destination job. Thus the source sets are disjoint and all contributions to a given vacant pair have one writer, including under the transpose. Pool barriers separate successive steps.
* VALID, triple.cpp. Each vacancy keeps its value and creates a weighted pair, one incoming edge has two continuations, and two unpaired inputs splice at weight x. A paired input is discarded except at the specified sole closure. In the transpose the vacant payoff is used before being changed. Reflection between the two lists changes only the coordinates. The left slot allows exactly one left terminal, introduced or still pending at plug. When plugging two occupied unpaired outermost positions, their surviving mates are in increasing order by noncrossing. The first two right emissions use the auxiliary slot and splice, the last plugs. With no left terminal yet, the final right end is carried to late. A prior left end precludes further creation. A premature closed cycle is rejected. A sole late closure gets the fixed empty payoff, with out[0] reset, so the rest must be empty. The closure code is used only with rev=true. For gaps a,b there are exactly a-1 and b-1 intermediate rows.
* VALID, infinite extensions. Empty outside padding gives nested finite sums, counted once at each height bound. The lower run floors after truncating at 10w+20 rows each side. The upper proposals dominate the empty seed by monotonicity and checked extrapolation. The maxima loop checks both upward images. Induction bounds each finite iterate by the proposals, and their exact limits are fixed points by finite-dimensional continuity. Using the images at loop exit and further upward iterations still dominates these limits. Plug and dot products are positive. No rate of decay is assumed.
* VALID, kernel.cpp. The unchanged and link branches implement all four vertex cases, rejecting closure. Layer::setup expands all reachable zero-emission rows before moving on. Slots 0..16 suffice for d=10, and state indices are small (at most the noncrossing matchings on 16 slots per fixed terminal count). In half(), the zero-left empty seed persists since a cycle cannot close. The three-left inhomogeneous equation is iterated from zero. For one and two left contacts, age and countdown propagate in opposite orders with no same-counter dependency. Third emission consumes only index 0. Equality of rounded iterates suffices, upward by induction and downward by bounding each finite iterate. The second contact multiplies by the coefficient once. Reversing scan direction swaps gaps, and changing input type swaps them again. The upward scan ends just before the middle right contact, downward includes it. Age and countdown refer to the same cross-interface distance, including distance one. fits checks occupancy, reverses top terminal indices, joins each pair once and tests exterior links. With exactly two remaining ends, any other component would be a cycle. Summing compatible states before the dot product preserves multiplicities.
* VALID, arithmetic. Unsigned products fit 128 bits, even with the ceiling bias since (2^64-1)^2+(2^64-1)<2^128. Wrapped additions and dot-product accumulations abort. Scaled quotients leave room for the ceiling increment. All used weights are nonnegative, so high-half floors/ceilings, powers, scalar products and end dot products are outward. collect.py floors q, uses modes 1/2, checks subprocess success and renames only completed outputs. verify.py halves 57-bit units by floor/ceiling. Positive products and transposed pairings take like endpoints. Every subtraction takes opposite endpoints, clipping only the lower endpoint of a known nonnegative remainder. In particular lower I,F need upper products, lower T needs lower A and upper single terms, and lower K,V need upper excluded T terms. The suffix sums start at M-i+1. For u/S=U and w=fU/S, v <= SV, y <= S K U imply f(u-y)<Sv suffices. Components with u<=y impose no upper limit on f. The certified lower bound is (mS+fz)/S^2. Python has unbounded integers and floating output has no logical role.
* VALID, one-column check. The two segment weights multiply to x^(b+1) times B1 minus the excluded tail inside the parentheses, i.e. x^(b+1)(B1-x^(a+1)/(1-x)). The displayed TeX is damaged. The generic references to trial.txt mean trial48.txt here. At the degenerate mathematical boundary D=0, s=M, the series just stops. verify.py expects a nonempty K sum to choose a factor and is not a general checker for that case.

## Independent tests and method

* `python3 -B -u direct.py` traces simple paths from the highest right terminal, charging each visited vertex and taking forced exterior jumps. No row transfer. It tests B and all four bottom C entries for G=2 against the unmodified triple.cpp with the replacement include. At x=1/2 each box has <=36 vertices so the lower run is exact in units 2^-57. At the target q the same finite sums must dominate the downward-rounded values. For A each input is a basis vector with both prescribed orientations. The left jump length and its lower endpoint determine both possible free ends. For fixed orientation there are at most three outgoing directions per occupied vertex after entry, and two choices of left jump direction once. Thus both orientations together have <=4*3^n paths of n vertices. At x=1/128 we can enclose the entire tail after n=13 by a geometric series and compare with both endpoints of the unmodified kernel.
* `python3 -B -u chains.py` compares the stopping rule with all decompositions satisfying the last-suffix constraint for every eligible-cut subset through width 12 and all integer M=1..4, s=1..M, D=M-s..M. It also directly grows walks from the first east step through length 15, tabulates irreducibles by length, width and seam locations/gaps, and compares each selected count by length and number of selected seams with (1)-(5) using exact polynomial convolution and path-traced B,C,A for G=1,2. A one-to-three end needs >=3 vertices, so C only needs degree 12 and A degree 9.
* `TMPDIR="$PWD/replay/tmp" CLANG_MODULE_CACHE_PATH="$PWD/replay/tmp/modules" c++ -O3 -std=c++17 -pthread wordcheck.cpp -o wordcheck && ./wordcheck` checks the reconstructed blocks for every word length 3..20 and every used slot position up to reflection. For length through 12 it enumerates ternary words, parses mates independently and compares both forward and transpose on an exactly representable nonconstant vector.
* `python3 -B recheck.py` checks copies against given/, redoes the interval calculation from the new tables by taking one requested endpoint at a time and clipping once after all terms, hashes its own inputs to retrieve the 220 transfer results, and tests reflection on the trial and V_7 for every d. It independently recomputes the factor, margins and final inequality.

## Test outputs

My first chains.py test compared a partial series known through degree 12 to a product still carrying terms through 15 (chains-initial.log). I corrected both sides to the same degree before subtraction. The unaffected complete-path totals are checked through 15. Final direct.py, chains.py and wordcheck outputs follow.

```
B,C boxes: widths 1..4, padding 0..2, G=2, 2525597 paths, 120 comparisons PASS
B,C counts (width 2, padding 1): [9, 18, 36, 44, 84]
A: widths 1..3, G=2, all basis inputs and outputs, x=1/128, through 13 vertices, tail in S units <= 4782969/1073741824000
16086 paths, 48 two-sided comparisons PASS
122850 abstract seam patterns and parameter choices PASS
irreducibles by length 1..15: [1, 2, 2, 2, 2, 4, 10, 26, 56, 118, 256, 586, 1386, 3262, 7690]
G 1 30 parameter choices, all lengths and seam counts PASS
G 2 30 parameter choices, all lengths and seam counts PASS
D[20][0] 50852019; disjoint slots through n=20: 760181830; explicit forward and transpose through n=12: 138226 PASS
```

Additional edge test from replay/ with `echo 1 > edge-trial`, `python3 -B collect.py edge 2632780 1 1 1` and `python3 -B -u verify.py edge edge-trial edge-cache 1 0 1`. This failure to handle an empty K is outside the certified instance. It cannot give a false pass.

```
1/2 t1-1 0.01s
super iteration 0
2/2 t1-2 0.01s
width 1 B 60894295851706364 60894295851714614 I 60894295851706364 60894295851714614
base 60894295851706364 60894295851714614
start 1 gain 1125112962079204 1125112962079416 total 62019408813785568 62019408813794030
Traceback (most recent call last):
  File "replay/verify.py", line 110, in <module>
    factor=min((s*S-1)//(x-y) for x,y,s in zip(u,lower,source[0]) if x>y)
ValueError: min() iterable argument is empty
exit 1
```

## Uncached result

The corrected replay completed 34/34 tables and 220/220 kernel inputs from scratch. The complete driver log is [replay/run.log](replay/run.log), with the full integer output in [replay/actual.txt](replay/actual.txt). The driver used `python3 -B collect.py tables 2632780 48 17 4`, `python3 -B -u verify.py tables trial48.txt computations 17 10 7 >actual.txt`, `cmp actual.txt ../given/certificate48.txt`, `python3 -B small.py tables` and `python3 -B reference.py tables` in replay/. The reference uses finite padding and is only supplementary. Final driver lines, recheck.py output, and `shasum -a 256 replay/actual.txt given/certificate48.txt` follow.

```
byte comparison PASS
2305 one-column rational values enclosed
B1 44585065731088659430625966657946750465/52758514104973630951544120334161543168 0.8450781165363707 C1(1,1) 0.08835745284796212
single and triple 1 OK
single and triple 2 OK
single and triple 3 OK
single and triple 4 OK
single and triple 5 OK
strip 1 OK
strip 2 OK
strip 3 OK
strip 4 OK
q, reduced reciprocal, decimal cross-product margin: 7006564951765643774 9223372036854775808/3503282475882821887 68828
trial size, min, max: 2304 8845521242193 1095012516640873
reconstructed 220 kernel inputs; 10 reflection intervals overlap
min v, min y, min strict slack, (a,b): 1091665108349 7761203454160 39981395150000 (43, 19)
S,m,f,z: 72057594037927936 71707670591217509 71010506477427281 385991980983321
m*S+f*z, S^2, difference: 5194491702933266273845222494811625 5192296858534827628530496329220096 2194844398438645314726165591529
PASS
5c7d955f739302dc500998b4fcc1157133305077f4050af259a1c438d7013382  replay/actual.txt
5c7d955f739302dc500998b4fcc1157133305077f4050af259a1c438d7013382  given/certificate48.txt
```

VALID, exact inequality and reduction. All 2304 component slacks S v_i - f(u_i-y_i) are strictly positive. The positive difference above proves the strict lower bound by (6). The decimal margin is 100000*2^64-263278*q. No mathematical counterexample found.

## Follow-up with the supplied include

During the replay, given/NOTE-added-file.txt and given/round1/check.cpp appeared. I inspected the file, saved `diff -u replay/round1/check.cpp given/round1/check.cpp` as [original/include.diff](original/include.diff), and ran `sh original/build.sh`. This recompiles given/triple.cpp directly against the supplied include. The new uncached tables for widths 1..14 matched both ways, as shown in [original/run.log](original/run.log). The full 1..17 replay above used the independent include. To check equivalence also at the largest widths I ran `c++ -O3 -std=c++17 -pthread original/compare.cpp -o original/compare && ./original/compare` with the same temporary directory settings as wordcheck.

```
28 files identical
max supplied D through n=22: 995742748
n=3..20, all positions up to reflection: 19579 active jobs, 3893917 blocks equal
n=2..20: 79288841 full words checked for rank, flip and boundary mates PASS
```

* VALID, supplied include. add performs the same unsigned wrap check. Both D recurrences agree. The supplied table through 22 is safe in signed int, verified by the recurrence in Python integers as well. The prefix routines test the same remaining-length condition. Testing reached all words because the ranks came in full consecutive order up to D[n][0]. The mate search uses a sign change for a reverse scan which preserves its first return to zero.
* VALID, Step. The supplied code drops jobs with h=r+2 after dispatching their two-close data. My equivalent jobs are idle. The ordering of the two single placements is swapped in symmetric operations. The supplied lookup for two closes uses the rank of the modified prefix instead of a string key. For two opens it recursively tracks both suffix ranks until first descent. After normalizing the order of independent contributions every active job, two-close list, cycle index and block matches. Traversal order is immaterial for these separately rounded nonnegative terms. The old weight and old Step::apply, Sweep and Bridge in check.cpp are unused. triple.cpp uses its own timesx and step.
* VALID, parallel. Supplied dispatch_apply_f is synchronous and partitions [0,n) by consecutive floor divisions with at most four chunks when threads=4. The independent pool uses a barrier and may serialize short ranges. The disjointness test proves that scheduling cannot affect results. No missing mathematical premise remains. The absent runcheck.sh concerns packaging only.

VERDICT: CORRECT
