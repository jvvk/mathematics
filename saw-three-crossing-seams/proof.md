# A lower bound from three crossings

## PROVED — definitions and decomposition

Use nearest-neighbour self-avoiding walks on the square lattice, started
at the origin. Write c_n for their number at length n. Splitting after m
steps and recording the second piece up to translation gives
\(c_{m+n}\le c_m c_n\). For \(n=am+b,\ 0\le b<m\),
\(c_n\le c_m^a\max_{0\le j<m}c_j\). Taking nth roots, then the limsup,
then the infimum over m gives existence of
\(\mu=\lim c_n^{1/n}=\inf_{m>0}c_m^{1/m}\).

A bridge of width w starts with an east step, stays in columns 1 through
w after its initial vertex and ends in column w. In these w columns put
a left half-edge at the first vertex and a right half-edge at the last,
both horizontal, and delete the origin. This describes one path, taken
modulo vertical translation. It can pass straight through a single vertex.
Restore the walk by translating the first vertex to (1,0) and prepending
the origin. Its length equals the number of occupied vertices in the
columns. Give each such vertex weight x, with x positive. Exposed half-edges
cost nothing. Gluing adjacent column blocks thus multiplies weights.

A line between adjacent columns is a cut. A single is a cut traversed by
exactly one edge. In a bridge that edge goes east, separating the earlier
and later vertices. Cutting the path there, leaving one half-edge on each
side, gives two bridges. A bridge is irreducible if it has no single
among its interior cuts. Every concatenation of irreducibles is a walk
and its pieces are recovered uniquely from the singles.

We also use strips with one or three half-edges on each vertical side.
Inside, all occupied vertices have degree two including those half-edges,
and cycles are forbidden. Therefore the components are paths pairing the
exposed ends. The pairing is noncrossing by planarity. All heights are
allowed. A triple is eligible when its two gaps in increasing row order
are each in \(1,\ldots,G\). A seam below always means a cut with exactly
three edges forming an eligible triple. With one left end and three
right ends the left end pairs to the bottom or the top right end. Pairing
to the middle would alternate with the other pair around the boundary.
Call the two possible types bottom and top. These partial configurations
can be disconnected and this is essential.

Record a vertically reflection-symmetric collection of such configurations
by a vector u of \(G^2\) weights for the bottom type only. At gaps (a,b)
the top weight is \(u(b,a)\). Vertical translations are factored out,
for instance by fixing the bottom right end at height 0. Reflect a second
collection horizontally to use it as a right piece. Given equal gaps,
there is exactly one relative translation to glue all three ends. Equal
types form a detached cycle and opposite types give a single path. Thus
the weight of successful gluings is
\[
 [u,v]=2\sum_{a,b=1}^G u(a,b)v(b,a).
\]
The two terms for opposite types are equal after exchanging a and b
in the sum.

Write \(B_w,I_w\) for the weights of bridges and irreducible bridges,
and \(C_w,F_w\) for the vectors of one-to-three pieces without and
with the restriction of no interior singles, respectively. For w positive,
cut at the first single if present. The left block has only two exposed
ends and is an irreducible bridge. This proves
\[
 I_w=B_w-\sum_{i=1}^{w-1}I_iB_{w-i},\qquad
 F_w=C_w-\sum_{i=1}^{w-1}I_iC_{w-i}.                       \tag{1}
\]
There is no restriction on the vertical extent of the concatenation.

## PROVED — transport between seams

Let \(A_d u\) append d columns with three left and three right ends
to a vector u. Match all three left ends to the input, retain only an
eligible right triple, and discard every result containing a cycle.
The output uses the same bottom convention. For an abstract input one
can do this by joining the two paired left ends externally and keeping
the other end free. This works since everything left of the cut can
affect the extension only through its pairing and end positions. No
vertices are shared between blocks. In evaluating a bottom output one
can also join the lower two right ends externally and reject cycles.
A top output would have these two already paired and would close a
cycle. A bottom output gives a path with two free ends after that join.
This test also excludes cycles that were already present.

The same operator with no interior singles in the d columns is
\[
 T_d u=A_d u-\sum_{i=1}^{d-1}[u,F_i]C_{d-i}.                \tag{2}
\]
Indeed, if the first interior single is at i, the columns through i
form a horizontally reflected one-to-three piece with no singles.
Gluing it to u must yield a single path to that single. The rest is
arbitrary. Conversely all such choices glue. With the additional
restriction of no interior seams the operator is
\[
 K_d u=T_d u-\sum_{i=1}^{d-1}T_{d-i}(K_i u).                \tag{3}
\]
Here one cuts at the first interior seam. Any cycle in an intermediate
piece would persist in the final piece. Conversely testing for cycles
at each join suffices. These arguments establish the identities also
for arbitrary nonnegative symmetric input weights by linearity. In
particular all three operators are positive in the sense of preserving
componentwise nonnegativity. The subtraction formulas implement exact
partitions. Finiteness for the entries needed in the computation follows
from the upper transfers below. In particular a finite upper check for
\(A_d u\) on a strictly positive u bounds every basis column of that
nonnegative operator.

## PROVED — a recognisable family of long irreducibles

Fix \(1\le s\le M\) and \(M-s\le D\le M\). Include all irreducibles
through width M. For widths greater than M use the following deterministic
rule.

1. Find the first seam among positions s through M, counting columns from
   the left. Reject if there is none.
2. If at most M columns remain, finish with those columns.
3. Otherwise take the next seam strictly to the right, requiring its
   distance to be at most D. Reject if none is available in that range.
   Return to step 2.

All cuts inspected are interior, since the search radius in step 3
never exceeds M. At the first selected seam i the allowed vector is
\[
 V_i=F_i-\sum_{j=s}^{i-1}T_{i-j}V_j,\qquad V=\sum_{i=s}^M V_i.       \tag{4}
\]
The subtracted cases partition the excluded configurations by the first
seam in that window. All have no singles. A finish immediately at i
contributes \([V_i,R_i]\), where
\(R_i=\sum_{r=M-i+1}^M F_r\). The lower limit enforces total width
strictly greater than M. A finish just after a step of length d similarly
uses \(R_d\), since the number of columns remaining just before that
step must have exceeded M. This last condition also implies that all
earlier steps were required. No test on the width of a still earlier
prefix is needed.

Set \(K=\sum_{d=1}^D K_d\) and
\(L(u)=\sum_{d=1}^D[K_du,R_d]\). The total weight of the selected
irreducibles is therefore, as a nonnegative extended real sum,
\[
 P=\sum_{i=1}^M I_i+\sum_{i=s}^M[V_i,R_i]+
                      \sum_{j\ge0} L(K^j V).                  \tag{5}
\]
For each term of the series j counts the steps before the last step.
The intervening pieces have no singles and all their joins are triples,
so every successful gluing is irreducible. Deterministic selection
recovers every piece, including the last step and its final suffix.
Thus the series has no multiplicities even for paths with many seams
inside the final suffix.

A finite positive vector w satisfying \(w<V+Kw\) componentwise gives
\[
 P\ \ge\ \sum_{i=1}^M I_i+\sum_{i=s}^M[V_i,R_i]+L(w).       \tag{6}
\]
Here we require V strictly positive as well. Start \(b_0=0\) and
\(b_{j+1}=V+Kb_j\). These vectors increase and tend coordinatewise
to \(b=\sum_{j\ge0} K^jV\), with infinite entries allowed. If
\(\lambda=\min(1,\min_i b_i/w_i)<1\), then
\(b=V+Kb\ge V+\lambda Kw\). When \(\lambda>0\) this is strictly
greater than \(\lambda w\) in every coordinate, contradicting a
minimiser. To exclude zero we explicitly check \(V>0\) in the
certificate. Hence \(b\ge w\). Applying L gives (6) by positivity
and finite-dimensional monotone summation.

If the right side of (6) exceeds 1, some finite selection of the
irreducibles already has weight greater than 1. Its polynomial still
exceeds 1 at some \(0<t<x\) by continuity. Concatenating arbitrary
finite sequences of this selection gives distinct walks, so
\(\sum_{n\ge0}c_n t^n\) dominates a divergent geometric series. The
root test implies \(\mu\ge1/t>1/x\).

## PROVED — what the integer transfer programs check

All vector inequalities below are componentwise. Rounding performed in
a positive sum or product preserves a bound in the chosen direction.
All powers of x use \(x=q/2^{64}\).

### The common vertex rule

Scan rows bottom to top, each from left to right. Processed path
components pair occupied edges at the frontier, including fixed terminal
slots. At a vertex, the left and below inputs give way to above and
right outputs. With no inputs, either use no edge (weight one) or
create a pair of outputs. With one input, move its partner to either
output. With two inputs from different pairs, connect their partners
and leave no output. Reject two inputs already paired, except for the
specific final closure below. Every used vertex costs x. These cases
are exhaustive by degree two. The states record enough information
because only remaining edges can be selected in future and the only
global obstruction is a detached cycle. Each actual configuration
determines exactly one history of local choices.

### Computing B and C in triple.cpp

A row boundary word has a left terminal slot, w vertical slots and,
when needed, a far right slot. A slot can be vacant. During a row there
is one extra slot for the horizontal edge. In boundary order, a planar
matching is encoded by dots and balanced parentheses. The area inside
a processed region can be regarded as a disk with terminals on its
boundary, so alternating partners would force an intersection. The
wire below joining two consecutive right terminals stays outside this
region. The other outside connection runs around the processed bottom
between the outermost slots. Both preserve planarity. Thus the word
uniquely specifies all partners.

Before the last right terminal, the left slot is vacant if the left
end has not yet been used. At the left boundary always allow a vacant
input and also, if the slot is vacant, allow creation of a pair between
it and the horizontal input. At the right boundary normally require
the horizontal output to be vacant. These rules are enter and exit0.

For B demand one right terminal at a fixed row. For C demand three,
at rows \(0,a,a+b\). At the bottom one keep the output as the extra
slot. Carry it through the intervening rows. At the middle one join
this slot to the new output and discard any cycle. These two actions
are exit1 for the two word sizes. After this join the extra slot
disappears. The exterior join excludes exactly the unwanted top type
from successful complete configurations. A top type would have its
lower two right ends paired internally. A bottom type becomes a path
from the left to the highest right terminal.

At the last right terminal join the output around the exterior to
the left slot (plug). If the left slot was vacant, make it an open
end paired to the output's former partner. It must eventually be
consumed by a left input. If the slot was occupied, join the two
old partners and vacate the slot. If this would close a cycle, accept
only if there are no other occupied slots. After this row, an occupied
left slot can be retained or consumed by moving its end to the
horizontal input (late). A vacant left slot now stays vacant. No
further right end is allowed.

The exterior wiring turns the desired path into one cycle. The only
permitted closure is a cycle with no remaining occupied slot after
all necessary terminals have appeared. A pending left slot would
itself be occupied, preventing premature closure. Once closed, the
rest of that row and all subsequent rows must be unused. In the
transpose sweep a closure therefore receives x times the fixed
empty-state payoff from the end of the row, independent of the
current intermediate vector. The empty state at row start after
plug is already finished, and its payoff is reset to that same value.
These two details exclude extra components both within the closing
row and in later rows. Removing the exterior wires recovers exactly
the required paths.

In real arithmetic let l be the column of partial weights below
the first right terminal and r the column of completion weights
above the last one. Starting from the unit vector supported on the
empty state, each extra row acts on l by its ordinary forward matrix
and on r by the transpose of the late row matrix. Inserting an
unused row at the outside includes the previous cases, or equivalently
the first iterate dominates the initial vector and both maps are
positive. Monotone limits count all finite extensions. The lower run
uses \(10w+20\) rows each side. For an upper bound the program first
proposes two nonnegative vectors dominating the initial ones. It
iterates taking maxima with the rounded-up images until BOTH images
are no larger than the proposed vectors. The initial proposal is
twice a later iterate minus an earlier one, with monotonicity checked.
Only domination and the verified inequality matter. Induction bounds
every finite extension. Further rounded-up iterations preserve the
upper bound since the exact limit is fixed by its finite linear map.

The remaining finite rows are evaluated by a dot product. For B apply
the transposed plug row to r and pair it with l. For C use that same
transposed row followed by b minus one ordinary transposed rows.
On the other side run the first right emission, a minus one intervening
rows, and the middle emission. Pair the two vectors immediately after
the middle row. These are independent extensions of every state at
that interface, and the transpose uses the very same local transition
weights. This proves the bounds simultaneously for all gaps.

The array indexing uses init, rankword, prefixes, reflection and the
Step constructor of round1/check.cpp. The dot, open, close order
gives contiguous blocks of suffixes for a fixed prefix. D[n][h]
counts suffixes of length n finishing at balance zero from balance h
without going negative, by summing the three possible next symbols.
Reversing a word and exchanging opens and closes just changes
coordinates. Row::sweep does this once, and the exit maps take
reversed words. The transpose runs those operations in reverse order.

For clarity, in step the two possible placements of one occupied
slot map to their sum times x in both placements, a symmetric
operation. Two vacancies give the unchanged entry plus a new ()
entry weighted by x. The distinct occupied inputs )( simply disappear
into the two vacancies, (( additionally changes the first subsequent
close descending by one from the new balance to an open, and ))
uses the reversed rule. These are precisely the blocks and cc lists
constructed by Step. Each (( suffix is partitioned by that first
descent, leaving a common suffix in its source and destination.
Each )) source is assigned to the unique destination prefix by
changing the matching opening bracket. Thus jobs own disjoint array
entries. In the transpose each distinct double input receives x
times its vacant destination, then the vacant entry receives the
weighted () payoff in addition to its own, and the () input is
zeroed except for the late closure. Invalid blocks have size zero.
The maximum word length here is 20, with 50,852,019 words. Ranks
and block indices fit signed 32-bit integers. No output depends
on scheduling.

### Computing A in kernel.cpp

Here the narrow strip has d columns. It is scanned from both
vertical extremes toward the middle right terminal. Neither side
uses a wired closure during its scan. Each state is an explicit
array of mates of the exposed edges, with separate slots for up
to three left and three right terminals numbered in encounter order.
The row routine enumerates the vertex rule above, optionally introducing
the next left terminal and recording whether the row emitted a right
edge. link creates a pair, moves a single end, joins two different
pairs, or reports a forbidden cycle. The row weight is \(x^n\)
where n is the number of occupied vertices. The Layer construction
enumerates the reachable rows by closing under zero right emissions
before passing to the next layer for one emission.

To sum over the locations of the three left terminals, use the
following counters with distances starting at one.

* Before the first and after the third use no counter.
* After the first, store the distance from it to the next row.
  Increase by one on skipping that row and discard distances above G.
* When emitting the second, take this distance i and choose the
  distance j to the third, multiplying by the input coefficient
  for (i,j). Carry j as the distance from the current row to the
  third. Decrement on skipping, and require the third exactly when
  the stored distance is one.

For bottom input use u in the upward scan and its transpose in
the downward scan. For top input interchange these. Exactly one
of the scans will contain the second left terminal, so the
coefficient is included just once.

Before the first right emission allow arbitrarily many rows.
The forward recurrence starts with unit weight on the empty
state. That entry remains constant since a closed loop is forbidden.
Its successive vectors increase by padding on the outside. The
limit equations are triangular in left count. For count zero iterate
with the empty entry fixed. Count one has source from zero and
advances only in increasing age order. Count two has source from
one and advances only in decreasing countdown order. Count three
has a fixed source from two and is iterated starting at zero with
the source added each time. These are the least nonnegative solutions,
as can also be seen by grouping the histories by the row of each
left emission. The two iterative stages stop only at exact equality of
successive integer vectors. A stationary upward-rounded vector
dominates every finite sum by induction. A downward-rounded iterate
is bounded by the exact least solution. The code aborts if the
iteration limit is exceeded. All intermediate sums with counters
are then bounded by the same rounding rule.

For output gaps (a,b), the upward scan contains the lowest right
emission and a minus one further rows with no right emission. The
downward scan contains the highest right emission, b minus one rows
without, and the middle right emission itself. Glue at this interface.
Require matching vertical occupancy, a total of three left terminals,
and compatible counters. If one side saw one left terminal and the
other saw two, the former's age and the latter's countdown must
be equal. Both measure the distance across the interface from
the lone terminal to the row adjacent to the interface on the
other side. If the split is zero and three there is no counter.
This accounts exactly once for every vertical displacement of
the triples. To test the union of the two matchings, fits reverses
the numbering of the top terminals on each side and identifies
the vertical slots. It rejects cycles by disjoint-set union, also
when adding the exterior links dictated by the input type and the
bottom-output test described above. The resulting graph has two
degree-one ends and all other occupied vertices of degree two,
so absence of cycles is sufficient. The sum over compatible top
states before taking the dot product is distributivity.

### Integer arithmetic and the last test

triple.cpp uses units \(2^{-57}\), then verify.py rounds out to
\(1/S\), \(S=2^{56}\). kernel.cpp uses \(1/S\) throughout. All
weights use unsigned 64-bit integers. Multiplications use unsigned
128-bit products. For multiplication by x, the high half gives
the floor, and adding \(2^{64}-1\) before shifting gives the
ceiling without overflowing even at maximal operands. Other
scaled products and dot products use quotient and nonzero
remainder. Additions check wraparound and conversions check range.
The scripts use arbitrary precision integers. Floating-point
printing is diagnostic only.

verify.py takes lower and upper endpoints throughout (1)–(4),
using the opposite endpoint of the subtrahend and clipping only
known nonnegative lower bounds at zero. For the transport it runs
the positive operator A on each endpoint and subtracts the
single contributions with outward bounds. It computes a lower
integer m for S times the first two sums of (5). Let u denote
the positive integer array in trial.txt, so \(U=u/S\). Let
v and y be the lower integer arrays for \(SV\) and \(S K U\).
Let z be the lower integer bound for \(S L(U)\). The checker
requires v strictly positive, finds a positive integer f and
checks every inequality
\[
 f(u_i-y_i)<S v_i .
\]
This gives \(w=(f/S)U<V+Kw\). The last check is
\(mS+fz>S^2\), which implies the required result by (6).
There is no assumption about an eigenvalue, about the accuracy
of trial.txt, or about convergence of the infinite bridge series.

### PROVED — one-column values and additional consistency identities

For one column the bridge is a vertical segment with a distinguished
start, so (B_1=x(1+x)/(1-x)). For gaps a,b put the right ends
at 0,a,a+b. The upper segment has b+1 vertices. The other segment
starts at some integer height (t<a) and ends at 0. Summing its
weights gives
[
 C_1(a,b)=x^{b+1}left(B_1-rac{x^{a+1}}{1-x}ight).
]
small.py compares these rational numbers to the saved intervals.
Another check is ([u,A_d v]=[A_d u,v]) by horizontal reflection
of the full joined configuration. The script reflections.py compares
the corresponding intervals for the vectors at the first allowed
position and the trial vector. These checks are supplementary.

## CERTIFIED BY COMPUTATION — the instance

Use \(M=17,\ s=7,\ D=10,\ G=48\) and \(q=7006564951765643774\).
The certificate vector is trial48.txt, containing the 2304 consecutive
entries \(u_{a,b}\) with a the outer index and b the inner index.
The exact values in certificate48.txt are

    S       72057594037927936
    m       71707670591217509
    f       71010506477427281
    z         385991980983321

    m*S+f*z    5194491702933266273845222494811625
    S^2        5192296858534827628530496329220096
    difference    2194844398438645314726165591529

The component inequalities passed and the difference is strictly
positive. Also \(100000\cdot 2^{64}-263278q=68828>0\). Therefore
\[
 \boxed{\displaystyle
 \mu>\frac{2^{64}}{7006564951765643774}
    =\frac{9223372036854775808}{3503282475882821887}
    >2.63278.}
\]
The role of computation is exactly the finite verification above,
including the transfer bounds. No statement about the exact value of
the connective constant or the current record is needed.

Run sh replay.sh for a fresh check. See GUIDE.md for resumption.
The executable checker comprises triple.cpp with the indicated parts
of round1/check.cpp, kernel.cpp, collect.py and verify.py. It uses no
proposal code. For the earlier 2.63255 instance substitute trial.txt,
certificate.txt and \(M=17,s=8,D=9,G=44,q=7007177099659855127\).
