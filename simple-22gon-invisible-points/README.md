# A simple 22-sided polygon with two mutually invisible interior points

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="460" alt="The room: fifteen unit squares forming a simple polygon with 22 sides, each square labelled A, B, C, D or E. The interior points P and Q are marked; six open circles mark the grid points on the walls that are not corners. The squares at P are coloured A and B, those at Q are coloured D and E."></p>

<p align="center"><b>A mirrored room with 22 straight walls and no holes, containing two points that cannot light each other. To our knowledge the fewest sides previously published for such a simple polygon was 24.</b><br><sub>Tokarsky's question (1995), asked again by de Winter and Tokarsky (2026) · fewer than 24 sides: settled · fewer than 22: open · proof by hand, finite facts checked by computer</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Put a candle in a room whose walls are mirrors. Light that reaches a corner is absorbed. Tokarsky (1995) built a
26-sided polygonal room with two interior points that do not light each other, and asked how few sides such a room
can have. Castro (1997) found a simple 24-gon. De Winter and Tokarsky (arXiv:2611.13226v1, 2026) proved that a
hole-free lattice room with at least two sources has at least 24 sides on the isosceles right triangle tiling and at
least 34 on the square tiling, and asked whether a simple polygon with fewer than 24 sides can have two mutually
invisible interior points. The published rooms with 22 sides all have a hole touching the outer wall at one point
(Tokarsky, Thomson, Wolecki). Wolecki also reports an unpublished 22-sided example of Monteil; we have found no
published description of it.

**Theorem.** The simple polygon made of the 15 unit squares in the picture, with 22 sides, contains the interior
points P = (0, 0) and Q = (2, 2), and no light path in the room joins them.

The room is three reflected copies of a tile of five squares, as in Tokarsky's construction, but six grid points on
its walls are not corners, so Tokarsky's blocking argument does not apply. Each square gets the letter of the tile
square it folds onto, and crossing or bouncing off a grid line changes a ray's letter by a fixed transposition that
depends only on the line's direction and parity. Four passable wall points fold to right-angle corners of the tile,
where all squares have one letter and the folded ray turns back on itself; a half-turn about such a point shows that a
ray keeps its class, {A, B} or {D, E}, from one even grid point to the next. P lies in class {A, B} and Q in class
{D, E}. This answers the question below 24; whether fewer than 22 sides is possible stays open.

Preprint v1, 14 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25191809](https://doi.org/10.5281/zenodo.25191809); tag `simple-22gon-invisible-points-v1`. Hexagon: [2612.02631](https://hexagonmath.org/2612.02631).
The room and the proof were found by Codex (OpenAI) in a search directed by the author. Claude (Anthropic) checked
the proof line by line, wrote the verification code, which shares no code with Codex's, and did the literature
search and the exposition. The author is responsible for the content.

## Contents

- `paper/simple-22gon-invisible-points.tex`, `.pdf`: the note (5 pages).
- `verify/verify_room22.py`: exact checks of the following data, each read from the TeX source: the room, its
  colouring, the transpositions, the table of Lemma 3 with its P and Q labels, P and Q, the tile and fold images of
  Remark 4, the odd wall points, symmetry, returning ray and invisibility targets of Remark 5, and the bounds of
  Remark 7. It checks that the polygon is simple with the
  stated 22 sides, 15 squares and 28 boundary unit edges; that P and Q are interior; Lemma 2 on all 60 square sides;
  Lemma 3's passable points and colours; the class separations; the folding of Remark 4; the symmetry, self-visibility and
  invisibility claims of Remark 5; and Remark 7's ray trace over all 368 primitive directions with a positive
  control. The proof of Theorem 1 itself is by hand and is not checked by computer. Exits nonzero on the first
  failure; runs in about two seconds.
- `verify/mutants.toml`, `verify/mutate.py`: 18 wrong claims planted one at a time in the TeX source (side, square and
  edge counts, a square's colour, a transposition, two table entries, swapped table labels, Q, a caption corner, a
  fold image, a tile square, the symmetry line, the odd wall points, the bounce point of the returning ray, an
  invisibility target, the direction count, the control point); each makes the checks fail. A changed caption
  corner is caught by the caption-against-figure check, since one edit cannot move a corner in both places. A timeout or crash counts as a failure of the suite, not a rejection. The TeX is restored
  after each run.
- `verify/visual.py`: draws `visual.svg` from the same data.
- `verify/reproduce.sh`: runs all of the above and stops at the first failure.

## Reproduce

```
sh verify/reproduce.sh
```

Python 3.11 or later, standard library only.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS) and the code under the [MIT licence](../LICENSE-CODE).
