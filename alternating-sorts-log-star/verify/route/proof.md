# Alternating lexicographic sorts of a random binary matrix

All logarithms denoted by $\log$ are to base 2. Write $\ell(x)=\log^* x$,
the least number of iterations needed to reach a value at most 1, for $x>0$.
Let $T$ be as in the question, also for rectangular matrices, starting with
a row sort.

**Theorem.** For an $n$ by $n$ matrix of independent fair bits,
$$
\mathbb E|T-2\ell(n)|=O(1).
$$
In particular $\mu_n=2\log^* n+O(1)$.

The main part of the proof concerns a rectangle with $m$ rows and $N$
columns, where
$$
64\log N\le m\le4096\log N. \tag{1}
$$
After one sort, a smaller transposed rectangle runs its own sorting
process. A change to its leading columns changes the parent row order
and then the parent column order. This last implication needs a probabilistic
argument. It explains the factor 2.

## 1. Deterministic observations

Use stable sorts on labelled rows and columns and continue forever.
Equal vectors always remain equal. A sort leaves the matrix unchanged
exactly when it leaves the label order unchanged. The first unchanged
sort at a time at least 2 occurs at $T+1$, since then both directions
are sorted and every subsequent sort is unchanged.

For any $m$ by $N$ matrix,
$$
T\le 2\min(m,N)+2. \tag{2}
$$
In fact after the $j$th row sort its first $j$ rows are permanent (for
$j\le m$). Inductively, at that sort the columns are already in ordered
blocks according to the first $j-1$ permanent rows, with just one block
for $j=1$. Compare row $j$ with any later distinct row. In the first block
where they differ there is a column giving the pair $01$, since the rows
are sorted. As long as row $j$ stays in position, each column sort places
its zeros before its ones within this block. Thus the $01$ precedes every
$10$ there, while all earlier blocks still agree for the two rows. This
prevents a first displacement at any subsequent row sort. Ties are stable.
The same induction applies to columns starting at time 2. One opposite
sort after either side has become permanent suffices, proving (2).

We will use the following witness repeatedly just before a column sort.
In the current row order,
suppose a column is zero through position $i$ and one at $j>i$.
When columns are sorted it comes before every column giving $10$ on
rows $i,j$. Thus the next row sort keeps row $i$ ahead of row $j$.
If such witnesses exist for every $i\le r$ and $j>i$, the first $r$
row labels persist through all future sorts, since the same witnesses
continue to work. There is a transposed version for columns.

Define $U$ as the last time a row sort changes the order, counting time
1 in any case. Put $w(N)=\lfloor N^{3/4}\rfloor$. Let $V$ be the last
time a column sort changes the ordered list of the first $w(N)$ column
labels, or 0 if there is no such time. Then
$$
V\le T\le U+1. \tag{3}
$$
Indeed, once row order is permanent just one column sort is needed.

## 2. Detecting row changes

Assume (1) and take $N$ sufficiently large. Put
$q=\lfloor(\log N)/2\rfloor$, $p=\lfloor5(\log N)/4\rfloor$.
With failure probability $O(m^{-5})$ both statements below hold.

* The first column sort changes the first $w(N)$ list.
* For any two row orders whose first discrepancy is at a position
  $q<i\le p$, sorting columns under the two orders gives different
  first $w(N)$ lists.

First, the probability of any duplicate columns is at most
$N^2 2^{-m}$. Conditional on distinctness, for any fixed row order
the first $w(N)$ original columns are already in increasing order with
probability $1/w(N)!$ by exchangeability. Union bound over the $m!$
row orders. Both errors are $O(m^{-5})$ by (1).

For the second statement, for a fixed ordered set of $q$ row labels,
the number of columns zero on them is binomial with mean at most
$2\sqrt N$. The probability of exceeding $w(N)$ is exponentially small
in $w(N)$ by the binomial tail bound. We can union bound over at most
$m^q$ choices.

Now fix an ordered prefix of $i-1$ row labels and distinct further labels
$x,y$ proposed at position $i$. We want two columns that are zero on
the first $q$ rows, agree on the next $i-1-q$, and have opposite pairs
$01,10$ at $x,y$. Both columns will be in the first $w(N)$ in both
orders, and their relative order reverses.

To bound failure, first sample a Poisson number of columns with mean
$N/2$. For each of the $D=2^{i-1-q}$ middle strings, the two counts
of the indicated types are independent Poisson variables of mean
$\lambda=N2^{-i-2}$. All $2D$ counts are independent, by Poisson
splitting (the joint probability generating function for disjoint
types of probabilities $s_j$ is
$\exp((N/2)\sum_j s_j(z_j-1))$).
The failure probability is
$$
[1-(1-e^{-\lambda})^2]^D.
$$
If $\lambda\le1$, this is at most $\exp(-D\lambda^2/4)$, where
$D\lambda^2=N^2 2^{-i-q-5}\ge N^{1/4}/32$.
If $\lambda\ge1$, it is at most $(2e^{-\lambda})^D$, with
$D\lambda=N2^{-q-3}\ge\sqrt N/8$.
Failure decreases with sample size. The Poisson sample has size
at most $N$ with probability at least $1/2$ by Markov's inequality,
so at fixed size $N$ the failure probability is at most twice this
Poisson bound. Union bound over at most $p m^{p+1}$ choices, whose
natural logarithm is $O(\log N\log\log N)$. This proves the statements
uniformly, allowing orders selected using the matrix.

## 3. Exposing a smaller independent matrix

Here and below all estimates are uniform over (1) for sufficiently
large $N$. Set
$$
h=\lceil12\log m\rceil,\qquad
r=\left\lfloor\log\frac{N}{128\log m}\right\rfloor .
$$
Then $q<r$ and $r+m^{3/4}\le p$ for all sufficiently large $N$,
since $m=O(\log N)$.

Expose the first $h$ columns $X$. Order rows by $X$, breaking ties
stably. Except with probability at most $m^2 2^{-h}$, the keys are
distinct and this is exactly the time 1 order. Use this provisional
order for all exposures even on failure. Call the first $r$ rows $P$.
Expose the entries of the remaining columns $Y$ on $P$ alone.
Let $B$ be the ordered list of columns of $Y$ zero on $P$, in original
order, and $b=|B|$. The bits on the other rows of $Y$ are still
independent fair bits conditional on this exposure.

### A bound that also works when the smaller matrix is unsuitable

Call the following the basic event.

1. The $X$ keys are distinct and $64\log m\le b\le512\log m$.
2. For each $i\le r$ and $j>i$ in the provisional order some column
   of $Y$ is zero through $i$ and one at $j$.
3. All rows after $P$ are distinct when restricted to $B$.

The failure probability is $O(m^{-5})$. Indeed $b$ is binomial
with mean $(N-h)2^{-r}$ between $120\log m$ and $256\log m$ for
large $N$. The lower and upper Chernoff bounds
$\exp(-\delta^2\mu/2)$ and $\exp(-\delta^2\mu/3)$ for
$0\le\delta\le1$ and mean $\mu$ give the stated order of error.
Use $\delta=1-64/120$ for the lower tail and $\delta=1$ for the
upper tail, since $512\log m$ is at least twice the mean.
For each pair in item 2, conditional only on $X$, failure has
probability at most $\exp(-(N-h)2^{-r-1})$. Sum over at most $m^2$
pairs. For item 3, after the exposure with $b$ in range, use
$m^2 2^{-b}$.

On this event $P$ is permanent by the witness observation. Let $J$
be all columns zero on $P$. They come first at every column sort.
After time 1 the submatrix of the remaining rows on $J$ runs an
autonomous process starting with a column sort. Indeed the ordering of
$J$ is determined entirely by those remaining rows, and the remaining
rows are distinguished by $B\subseteq J$. The order of $P$ is fixed.
Once this process settles, one column sort suffices for the rest.
By (2) applied to the transpose, since $|J|\le h+b$,
$$
T=O(\log m) \quad\text{on the basic event}. \tag{4}
$$

### Isolating the smaller matrix

For $0\le i\le15$ let $Z_i$ count the rows zero on the first $i$
columns, with $Z_0=m$. Require the following conditions on $X$.

* $Z_{15}<r$, and none of $Z_0,\ldots,Z_{14}$ lies in
  $[r,r+m^{1/4})$.
* For all $1\le i\le15$ and $i<j\le h$ there is a row zero on the
  first $i$ columns and one at $j$.

They fail with probability $O(m^{-1/4})$. In fact
$\mathbb E Z_{15}=m/32768\le(\log N)/8$ and $r\sim\log N$,
so the upper tail is $\exp(-\Omega(m))$ by Chernoff.
For $1\le i\le14$ the largest atom of
$\operatorname{Bin}(m,2^{-i})$ is $O(m^{-1/2})$ by Stirling's
formula at its mode $\lfloor(m+1)2^{-i}\rfloor$.
There are at most $1+m^{1/4}$ integers in the forbidden interval
and $Z_0$ is outside it. The last condition fails with probability
at most $15h\exp(-m2^{-16})$.

Take $k$ maximal with $Z_k\ge r$ among $0,\ldots,14$.
Let $K$ be the first $k$ columns. The rows zero on $K$ are exactly
$P$ followed by a list $A$ of $a=Z_k-r\ge m^{1/4}$ rows, in the
provisional order. Precisely $K$ among the columns of $X$ are zero
on $P$. Indeed column $k+1$ has a one there since $Z_{k+1}<r$.
The $Z_{k+1}$ rows zero through $k+1$ are contained in $P$ and
witness a one at every later column of $X$ by the last condition.
Thus $J=K\cup B$.

Form the $b$ by $a$ matrix
$$
F=(M[A,B])^{\mathsf T},
$$
where $M$ denotes the parent matrix. Conditional just on $X$ and
$Y$ on $P$, this is an independent fair-bit matrix whenever the
exposed size conditions hold. Its dimensions satisfy
$$
m^{1/4}\le a\le m,\qquad 64\log a\le b\le4096\log a, \tag{5}
$$
by the bounds on $b$. Require also that its rows be distinct and
nonzero. The conditional failure probability is at most
$(b^2+b)2^{-a}$.

Define the good event by the basic event, the conditions on $X$,
the last requirement on $F$, and both conclusions of Section 2.
Its complement has probability $O(m^{-1/4})$. We do not claim
independence conditional on the good event.

## 4. Comparing the two processes

On the good event, at time 1 the rows start with $P,A$ and are
sorted by $K$. At the next column sort $J$ comes first. Within $J$,
$K$ stays in order by the transposed witness observation on the
pairs of columns in $K$. Every column of $B$ has a one on $A$,
where $K$ is zero. Thus $K$ comes before $B$, and the order of $B$
is determined by $A$ since the rows of $F$ are distinct. At the
next row sort $P$ stays fixed, and the rows remain sorted by $K$,
so $A$ stays together immediately after $P$. Their internal order
is determined by $B$ since they are distinct on $B$. This argument
repeats. Therefore step $s\ge1$ on $F$ starting with a row sort
is exactly the restriction to $B,A$ of step $s+1$ on $M$ with
the roles interchanged. The initial orders are correct by construction.

In particular
$$
U(M)\le U(F)+2,\qquad V(M)\ge V(F)+2. \tag{6}
$$

For the upper bound, the order of $B$ is permanent by parent
time $U(F)+1$. The next parent row sort permanently orders all
rows after $P$, since they are distinguished by $B$ and the leading
columns $K,B$ are now fixed.

For the lower bound, if $V(F)=0$ use the first conclusion of
Section 2. Otherwise let $s=V(F)\ge2$. At parent time $s+1$ a row
changes position within the first $w(a)$ positions of $A$. The first
discrepancy in parent row orders is therefore at some index $i$ with
$$
q<r<i\le r+w(a)\le p.
$$
At parent time $s$ the columns had just been sorted under the old
row order. At $s+2$ they are sorted under the new order. Section 2
says the leading $w(N)$ list changes, as claimed.

## 5. Summing the errors

For $M$ of dimensions satisfying (1), define the nonnegative quantity
$$
D(M)=(U(M)-2\ell(\sqrt N))_+
       +(2\ell(N^8)-V(M))_+,\qquad x_+=\max(x,0).
$$
The two arguments of $\ell$ avoid rounding issues at iterated
exponential thresholds. For large $N$ we have, by (1) and (5),
$$
\sqrt a\le\sqrt{4096\log N}\le\log\sqrt N,\qquad
a^8\ge m^2\ge\log(N^8).
$$
Thus $\ell(\sqrt N)\ge1+\ell(\sqrt a)$ and
$\ell(N^8)\le1+\ell(a^8)$. By (6), on the good event
$D(M)\le D(F)$.

Write $d(m,N)=\mathbb E D(M)$ for independent fair bits. On failure
of the basic event, $D(M)=O(m)$ by (2). On the basic event it is
$O(\log m)$ by (4), using $\ell(N^8)=O(\log m)$ from (1).
Consequently
$$
d(m,N)\le
\sup_{a,b\text{ satisfying (5)}}d(b,a)
+O(m^{-4}+m^{-1/4}\log m). \tag{7}
$$
For clarity, to bound the contribution on the good event, retain
only the conditions on $X$ and the size of $B$ needed to define
$F$ with (5). These conditions are measurable after the exposure.
Drop every remaining indicator multiplying $D(F)$, which can only
increase the expectation. Conditional on the exposure the resulting
expectation on the retained event is exactly $d(b,a)$.

The error in (7) is at most $C m^{-1/8}$ above some fixed threshold.
Strong induction in $N$ gives $d(m,N)\le H-2C N^{-1/8}$ for a constant
$H$. Indeed $a\le m\le4096\log N<N$ and
$2(m^{-1/8}-N^{-1/8})\ge m^{-1/8}$ for all sufficiently large $N$.
Choose $H$ to cover all smaller admissible dimensions, finitely many
by (1) and (2). Equations (3) and the monotonicity of $\ell$ give
$$
|T-2\ell(N)|\le 1+D(M).
$$
This proves the uniform rectangular estimate.

## 6. From a square to a rectangle

For large $n$ put $d=\lfloor\log(n/(256\log n))\rfloor$. Expose the
first $d$ columns. Let $S$ be the rows zero on these columns, in
original order, $m=|S|$ and $N=n-d$. The mean of $m$ is between
$256\log n$ and $512\log n$. Except with probability $O(n^{-3})$,
$m$ lies between $128\log n$ and $1024\log n$ by Chernoff,
so (1) holds. Conditional on the exposure the matrix $M$ on
$S$ and the remaining columns is an independent fair-bit rectangle.

Require for each $1\le i<j\le d$ a row zero through $i$ and one at
$j$. Failure has probability at most $d^2\exp(-n2^{-d})$ by a union
bound. Require also distinct nonzero columns of $M$, with conditional
failure probability at most $(N^2+N)2^{-m}$ on the size event.
All failures combined have probability $O(n^{-3})$.

The first $d$ columns stay first in order by the transposed witness
observation, using $S$ for witnesses against the remaining columns.
After the first row sort, $S$ is always the first block of rows.
Its internal order at each row sort is determined by the remaining
columns, and their order at each column sort is determined by $S$.
Thus $M$ runs from time 1 without a time shift, and
$$
T(M)\le T(\text{square})\le T(M)+1.
$$
Indeed after $M$ settles the entire column order is permanent, leaving
at most one row sort. Conversely, sortedness of the square in both
directions implies sortedness of this restriction at these times.

Since $\log n\le N\le n$, the two iterated logarithms differ by at
most 1. On success the absolute deviation for the square is bounded
by $3+|T(M)-2\ell(N)|$. Drop the indicators for success other than
the size event when taking this nonnegative upper bound, and condition
on the first $d$ columns. Section 5 bounds the resulting expectation
uniformly. Failure contributes $O(n^{-2})$ by (2), proving the theorem.

## Computational record

Run `python3 explore.py` for the initial prefix experiments
and `python3 check.py` for the independent enumeration and
projection tests. Both use NumPy. The saved outputs are
`exploration.txt` and `checks.txt`. The exploratory tuples give
the length of the unchanged prefix, number of unchanged positions,
and number of leading all-zero columns in the current orientation
after each sort up to $T$. The third statistic was uninformative.

The projection tests use $h=\lceil3\log m\rceil$ and
$r=\lfloor\log N\rfloor-4$ to make examples accessible. They test
the deterministic hypotheses directly, without the asymptotic size
requirements. They check the label orders step by step, including
the tail after one process has stopped. They also report the observed
gain in $V$, which depends on the detection property. No simulation,
finite enumeration, or numerical threshold is required by the proof.

The exact counts in order of increasing $T$ for $n=1,2,3,4$ are
$(2)$, $(11,5)$, $(190,316,6)$, and $(11265,49147,4716,360,48)$.
Of 300 sampled rectangles in the projection test, 23 met the tested
hypotheses. All 23 passed the order comparison and had the gain of
at least two in $V$. In 22 of those cases the smaller $V$ was positive.

Run `python3 -B extra_checks.py` to reproduce `extra_checks.txt`.
The square projection met the tested hypotheses in 283 of 300 samples.
In 195 of them the times agreed and in 88 the square took one extra
step. Among 450 comparisons of random row orders with first discrepancy
in the prescribed interval, all 450 leading lists changed and 428 had
the sufficient pair of witnesses with the zero block within the prefix.
These comparisons check individual pairs of orders. The uniform result
uses the probability bound in Section 2.
