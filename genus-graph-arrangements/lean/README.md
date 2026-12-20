# Lean verification of the genus witness bound

Lean 4.36.0 and mathlib v4.36.0 (commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The proof uses rational vector spaces. It has no solver dependency.

## Main results

[Surface.lean](Surface.lean) proves the following two statements for finite rotation systems covered by pairwise intersecting connected members.

* `Genus.Rotation.test_iff` proves that the whole graph admits an orientable completion of genus g exactly when every subfamily of at most 4g+4 members does.
* `Genus.sharp_test` proves `LocalTest g k ↔ 4*g+4 ≤ k`. For every natural g, the bound is optimal. Both directions use the same definition of completion.

[Sharpness.lean](Sharpness.lean) proves a stronger construction in the language of signed crossing words. For every g, `Ribbon.sharp_completion` gives 4g+4 strands with one crossing per pair. They admit a completion of genus g+1 and none of genus g. Every proper restriction admits one of genus g. In fact `Ribbon.completion_count` gives the minimum for every restriction, namely the number of four-strand groups surviving intact.

## From rotations to minimum genus

A rotation in [Rotation.lean](Rotation.lean) has a reference direction for each edge, a membership relation and distinct natural positions for the half-edges. Increasing positions at each vertex specify the rotation with a cut. Every finite cyclic order can be recorded this way by numbering the half-edges vertex by vertex. The selected graph uses the edges with at least one selected label. Vertices that become isolated stay in the model. Each adds a component, a boundary circle and a vertex, leaving genus unchanged.

`Cover` in [Walk.lean](Walk.lean) supplies one base vertex per member, access to member edges from that base, access to each vertex from some base and a common reachable vertex for each pair. One-vertex members, shared edges and multiple meetings are allowed. The completion theorem assumes a nonempty vertex set. The numerical theorem `Genus.optimal` in [Optimal.lean](Optimal.lean) also allows the empty graph.

1. [Walk.lean](Walk.lean), [Four.lean](Four.lean) and [Rank.lean](Rank.lean) prove the cycle generators, four-label cancellation and rank induction. The proof uses rational alternating bilinear forms and adds at most four labels for each two-dimensional increase in rank.
2. [Incidence.lean](Incidence.lean) and [Flow.lean](Flow.lean) relate closed walks to circulations and identify their annihilator with gradients on active edges. The skew form sums x(a)y(b) − y(a)x(b) over ordered pairs of germs a before b at a vertex. The coefficients are outgoing flows.
3. [Boundary.lean](Boundary.lean) defines boundary circles by identifying corners across empty slots and around the two sides of each band. [Euler.lean](Euler.lean) proves that differences of boundary colours give exactly the radical of the skew pairing. The kernel of this colour map consists of component constants. Rank-nullity gives the Euler equation. [Parity.lean](Parity.lean) proves even rank, so the halving is exact. With c components and f circles this gives

       rank + |V| + f = |E| + 2c,     rank = 2 ribbonGenus.

4. [Surface.lean](Surface.lean) assigns the f circles onto r complementary regions, each with its own nonnegative genus. The quotient linking graph components to adjacent regions must be connected. With total complementary genus H, gluing along circles imposes

       2g + |V| + 2r = 2 + |E| + f + 2H.

   Connectivity implies c+r ≤ f+1, so g is at least the ribbon genus. To achieve equality choose one circle from each component, join those circles by a single planar region and cap all others by discs. Any additional handles may go in that common region. This proves `Genus.Rotation.minimum`. The proof covers noncellular completions.

5. [Handles.lean](Handles.lean) gives the lower bound inside the rotation model by arranging four edges per handle in alternating order at a common vertex. Deleting any edge lowers the cycle dimension. This example allows multiple meetings. The next construction restricts each pair to one meeting.

## Signed crossing words

[Splice.lean](Splice.lean) starts at free terminal ends and adds crossings towards the initial ends. The ordered pair (x,y) specifies the rotation x+, y+, x−, y−. A boundary is recorded by its cyclic word of marked ends. An empty word still counts as a circle. Two marks on different circles cause a join. On the same circle they cause a cut. The first crossing of two nonempty bundles joins their marked circles and every remaining grid crossing seals another circle.

[Tile.lean](Tile.lean) proves all 16 restrictions of the four-strand piece by exhibiting the boundary operations. [Bundles.lean](Bundles.lean) proves the gluing formula for arbitrarily many pieces and all Boolean deletion masks. [Tensor.lean](Tensor.lean) proves that the number of circles is independent of the chosen trace. A direct two-colour matrix evaluation of the input gives exactly two to the number of circles. [Sharpness.lean](Sharpness.lean) checks the one-crossing condition, the genus and the minimum over complementary regions. [Block.lean](Block.lean) separately checks the six small dart tables by kernel reduction.

## Scope of the formal proof

Both results quantify over all genera. Neither uses a solver or a rank-to-genus hypothesis. The two models have separate formal definitions. The general lower bound already uses the same rotations as the upper bound. The stronger single-crossing construction uses the crossing-word model.

To interpret the latter in a rotation system, subdivide each strand at its crossings, take the prescribed alternating cyclic orders and follow the preceding half-edge after reversal. The two possible changes to boundary walks give the cut and join rules. To interpret a finite completion topologically, thicken vertices to oriented discs and edges to bands, then attach the indicated punctured orientable surfaces along their boundary circles. Conversely a regular neighbourhood of a rotation-preserving embedding and its complementary regions give such data. These translations are mathematical explanations outside Lean. The development does not formalise arbitrary continuous embeddings, the general k-form theorem over varying fields, or Conway's conjecture.

## Reproduction

In this directory, using a previously built checkout of the pinned mathlib with its dependencies, run

    sh recheck.sh /absolute/path/to/.lake/packages

Alternatively, to prepare a new Lake environment with network access, use

    lake update
    lake exe cache get
    sh recheck.sh

The first method was used for the recorded check. The script builds into a new temporary directory, treats Lean warnings as errors, displays the theorem types and axioms, and runs [Replay.lean](Replay.lean) in a separate Lean process. That file imports only library dependencies. It reads the compiled modules in sequence and calls Lean’s kernel replay on their declarations. It rejects any existing declaration with the same name and checks for the main theorems in the final environment. This uses the same kernel replay function as leanchecker. The standalone leanchecker utility crashed during the initial combined replay, so the script calls the replay function directly. This is separate from an external proof assistant or a recheck of all of mathlib. See [verified.txt](verified.txt).

## Mutation tests

`scripts/mutants.toml` holds 7 statement mutants, each a false claim (the test with $`4g+3`$ members, the genus of the tight example raised by one, the Euler relation without the factor two, and others); `scripts/check_one.sh` compiles the untouched modules once into `.mutbuild` and then each mutated file. All 7 are rejected and every control passes (`mutation-validation.log`). Run from `scripts/` with `GENUS_PACKAGES` set to the same `.lake/packages` as `recheck.sh`.
