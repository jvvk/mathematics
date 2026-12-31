# Sharp eventual thresholds for cubic chains and necklaces

**Theorem.** Every integer \(n\ge385\) admits a cubic chain. Every integer \(n\ge473\) admits a cubic necklace. Both thresholds are least possible for assertions of the form "every integer from here on".

This is a computer-assisted proof. The infinite step is a substitution argument. The finite statements used in it have explicit witnesses in [proof.txt](proof.txt), checked by [verify.cpp](verify.cpp). They do not depend on completeness of any search algorithm or on earlier tables of solutions.

## Verification

From this directory run

```sh
c++ -O3 -std=c++17 verify.cpp -o verify
./verify < proof.txt
```

Output obtained

```
40 skeletons verified
G 13441 verified
H 13441 verified
B 26881 verified
385..472 chains and 473..949 necklaces verified
F 14410 verified
ACCEPT 68778 lines
```

The certificate has 5,550,957 bytes. Its SHA-256 digest is
`99cf80beb3f15bd78e0cd0d63da2c87d454fb3e553f5067e4b967da2051acf77`.
To recreate the certificate and compare it with the supplied one, run `sh reproduce.sh`. This uses [search.cpp](search.cpp) and [finite.cpp](finite.cpp). I ran this and obtained `Regenerated certificate is identical.` The checker is independent of both programs.

## Discovery and conjecture

I began by counting degrees in the graph on 1 through \(n\) with edges for all cube sums. Some outputs were

| \(n\) | minimum degree | degree below 2 | degree 2 |
|---:|---:|---:|---:|
| 295 | 1 | 2 | 171 |
| 305 | 1 | 1 | 173 |
| 473 | 2 | 0 | 172 |
| 500 | 2 | 0 | 172 |
| 1000 | 2 | 0 | 2 |
| 3000 | 3 | 0 | 0 |

For instance, the row for 473 comes from enumerating the neighbors \(t^3-i\) that are different from \(i\) and in range. The leaves at 384 and 472 suggested the sharp eventual thresholds in the theorem. The proof below establishes the conjecture independently of the degree table.

Multiplication by 8 preserves cubes. The first attempt was to put each complementary pair of residue classes into one path, joining all paths directly. In the ordinary graph the five groups are \(\{0\},\{4\},\{1,7\},\{2,6\},\{3,5\}\) in one-based labels. Between groups a cube sum must be odd, since an even cube is divisible by 8. Three groups are even and two are odd, so direct cyclic alternation fails. The construction saves an initial interval for the joins. Prescribing just two small endpoints per path makes the joins independent of the large scale.

## Proof

Write \([a,b)\) for the integers from \(a\) through \(b-1\). Put
\[
L=240,\qquad T=8L=1920,\qquad N=8T=15360.
\]
In all four graphs below we seek a path or cycle visiting each vertex exactly once. Edges are undirected and require distinct vertices. Every cube test means a positive integer cube.

* \(F(n)\) has vertex set \([0,n)\) and tests \(x+y+2\). Seek a cycle. Adding 1 to every index gives the required necklace.
* \(G(n)\) has vertex set \([L,n)\) and tests \(x+y+2\). Seek a path from 240 to 241.
* \(H(n)\) has vertex set \([L,n)\) and tests \(x+y+1\). Seek a path from 240 to 241.
* \(B(m,n)\) has disjoint sets of vertices \(A_x\) for \(x\in[L,m)\) and \(D_y\) for \(y\in[L,n)\), with \(|m-n|\le1\). Only edges between the two sets are allowed, and they test \(x+y+1\). If \(m=n\), seek a path from \(A_{240}\) to \(D_{241}\). If the sizes differ, seek a path from index 240 to index 241 on the larger side. Swapping names of the sides handles \(m<n\).

**Finite statement 1.** The indicated paths exist for \(G,H\) with \(T\le n\le N\), and for \(B\) with \(T\le n\le m\le N\) and \(m-n\le1\). The indicated cycles exist for \(F\) with \(473\le n<N\). There are chains for \(385\le n\le472\).

These are the series and explicit rows checked below. It remains to raise the upper limits.

### Decomposition

Keep every index below \(T\) in the parent graph as a separate vertex, on both sides if applicable. Call this set the core. For any upper bound \(u\) and residue \(0\le r<8\), put
\[
c_r(u)=\left\lfloor\frac{u+7-r}{8}\right\rfloor.
\]
The indices of residue \(r\) in \([T,u)\) are exactly \(8z+r\) for \(L\le z<c_r(u)\). The following table partitions everything outside the core into smaller graphs. Each row with a range of \(r\) contributes one graph for each value of \(r\).

| Parent | Residues | Smaller graph | Map to parent |
|---|---|---|---|
| \(G(n),F(n)\) | \(r=0,1,2\), \(s=6-r\) | \(B(c_r(n),c_s(n))\) | \(A_x\mapsto8x+r,\ D_y\mapsto8y+s\) |
| \(G(n),F(n)\) | 3 | \(H(c_3(n))\) | \(x\mapsto8x+3\) |
| \(G(n),F(n)\) | 7 | \(G(c_7(n))\) | \(x\mapsto8x+7\) |
| \(H(n)\) | \(r=0,1,2,3\), \(s=7-r\) | \(B(c_r(n),c_s(n))\) | \(A_x\mapsto8x+r,\ D_y\mapsto8y+s\) |
| \(B(m,n)\) | \(r=0,\ldots,7\), \(s=7-r\) | \(B(c_r(m),c_s(n))\) | \(A_x\mapsto A_{8x+r},\ D_y\mapsto D_{8y+s}\) |

For the first two rows the new test sum is \(8(x+y)+6+2=8(x+y+1)\). For the third it is \(8(x+y)+14+2=8(x+y+2)\). For the last two it is \(8(x+y)+7+1=8(x+y+1)\). Thus every edge maps to an edge because \(8t^3=(2t)^3\). The displayed residues cover each index exactly once, keeping the two sides distinct in a bipartite parent.

Let \(u\) be the least parent upper bound, with \(u\ge N\). Every child bound lies between \(\lfloor u/8\rfloor\) and \(\lceil(u+1)/8\rceil\), inclusive. Writing \(u=8q+d\) with \(0\le d\le7\) shows these are \(q,q+1\). Hence every child is admissible, has bounds at least \(T\), and has strictly smaller bounds than \(u\).

### Joining paths

Replace each smaller graph in the table by two distinct tokens, in the order of its prescribed start and finish, mapped to the parent. The tokens stand for the endpoints of a whole path. A skeleton is an ordering of the core and all tokens, each once, subject to the following requirements.

1. The two tokens of each smaller graph occur next to each other in either order.
2. Every other consecutive pair passes the parent edge test on the represented vertices. For \(F\) include the closing pair.
3. The outer endpoints in \(G,H,B\) are the prescribed ones.

The token pair itself requires no edge test. Replace it by the entire corresponding path, reversing if needed. Condition 2 validates all joins. The partition proves that every vertex occurs exactly once, and condition 3 preserves the prescribed endpoints. This is also valid for the cycle.

**Finite statement 2.** All 40 required skeletons exist. These are exactly the first 40 rows checked below. To see sufficiency, increasing a parent bound by 8 raises every associated \(c_r\) by one. Increasing both bounds together in \(B\) therefore preserves all comparisons of child bounds. The tokens depend only on these comparisons and on the fixed residues, since child endpoints have indices 240 and 241. The core is unchanged. Thus \(F,G,H\) each need eight patterns. After exchanging sides as needed, \(B\) needs eight patterns for each of \(m=n\) and \(m=n+1\), indexed by \(m\bmod 8\). No large parameter remains to be checked.

**Induction.** Prove the path assertions simultaneously by strong induction on the least upper bound \(u\ge T\). If \(u<N\), the largest bound is at most \(N\) and finite statement 1 applies. If \(u\ge N\), use the smaller paths by induction and substitute them into the appropriate skeleton from finite statement 2. This includes \(B(N+1,N)\). The path assertions now hold without an upper limit. The same decomposition for \(F(n)\) uses only these path assertions, so its cycles exist for every \(n\ge N\). Finite statement 1 supplies all smaller required sizes. Cutting a cycle at any edge gives a chain.

**Sharpness.** At \(n=384\), the vertices 256, 343 and 344 have sole neighbors 87, 169 and 168 respectively. Each would have to be an endpoint, which is impossible. At \(n=472\) the only neighbor of 256 is 87, since the sum 512 would require 256 itself and the sum 729 would require 473. A cycle is impossible. This proves both least eventual thresholds, without making any assumption about sporadic smaller sizes.

## How to check the finite statements independently

Each certificate row is a list of decimal integers. Row numbers below start at 1. Positions inside rows and paths start at 0. The graph labels are as in the proof except when explicitly one-based. For \(B\), encode \(A_x\) as \(2x\) and \(D_x\) as \(2x+1\).

* Rows 1–16 are the \(B\) skeletons. For each \(m\bmod8=0,\ldots,7\), take the balanced case first, then \(m=n+1\). Rows 17–24, 25–32 and 33–40 are the \(H,G,F\) skeletons respectively in order of \(n\bmod8\). Use any representative upper bounds at least \(N\) with these residues and differences. For each graph, number the tokens consecutively from \(T\) (from \(2T\) in \(B\)), in table order and increasing \(r\), start before finish. Core vertices keep their encoded labels. Verify the permutation, the consecutive token pairs, all other adjacencies and the outer endpoints as specified above.
* Rows 41–13481 and 13482–26922 describe \(G,H\) respectively for each upper bound from \(T\) through \(N\).
* Rows 26923–53803 describe \(B\) in order of \(k=m+n\) from \(2T\) through \(2N\), with \(m=\lceil k/2\rceil\), \(n=\lfloor k/2\rfloor\). The encoded labels are exactly \([2L,k)\).
* Rows 53804–54368 are ordinary **one-based**, full permutations for sizes 385 through 949. Check cube sums along each row and also around the end for sizes at least 473.
* Rows 54369–68778 describe \(F\) in order from 950 to \(N-1\).

For each of the four series \(G,H,B,F\), the first row is a full path or cycle listing. In each subsequent row, process entries from left to right. The single \(-1\) appends the new largest label. An entry \(j\ge0\) reverses the suffix strictly after position \(j\) in the current listing. At the end of each row check the full permutation, endpoints and all edges, including closure for \(F\). Intermediate orderings need no assumptions. The code checks every finished listing from scratch. The largest tested sum is below 100000, and the checker marks cubes using only integer multiplication.

## Search and additional tests

For the skeletons I treated the artificial connections between token pairs as mandatory. I grew paths greedily, occasionally reversing a suffix to change the free endpoint while keeping those pairs intact. I used a breadth-first search among possible endpoints to extend each consecutive base case and restore its prescribed finish. In the smaller graphs I instead branched on edge choices subject to the two required edges per vertex and excluded premature cycles. To find a chain I added a temporary vertex adjacent to 256 and a trial second endpoint, then deleted the temporary vertex from the cycle. Fixing the second endpoint greatly reduced the search. Only positive witnesses enter the proof.

[construct.cpp](construct.cpp) expands the substitution and checks the resulting permutation and cube sums directly. For example, run

```sh
c++ -O3 -std=c++17 construct.cpp -o construct
./construct 1000000 > necklace.txt
./construct --check 385 472 473 949 950 15359 15360 15361 15362 15363 15364 15365 15366 15367 122879 122880 122881 1000000 1234567
```

All these tests returned OK. The sample program limits its input to 100 million for storage and integer arithmetic. The mathematical induction has no such limit.

There is no remaining unproved step in the eventual-existence claims beyond the explicitly reproducible finite checks. A further question is whether the finite interval of base cases can be replaced by a short hand construction.
