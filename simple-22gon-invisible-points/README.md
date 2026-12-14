# A simple 22-sided polygon with two mutually invisible interior points

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="460" alt="The room: fifteen unit squares forming a simple polygon with 22 sides, each square labelled A, B, C, D or E. The interior points P and Q are marked; six open circles mark the grid points on the walls that are not corners. The squares at P are coloured A and B, those at Q are coloured D and E."></p>

<p align="center"><b>A mirrored room with 22 straight walls and no holes, containing two points that cannot light each other. The fewest sides previously published for such a simple polygon was 24.</b><br><sub>Tokarsky's question (1995), asked again by de Winter and Tokarsky (2026) · fewer than 24 sides: settled · fewer than 22: open · proof by hand, finite facts checked by computer</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Put a candle in a room whose walls are mirrors. Light that reaches a corner is absorbed. Tokarsky (1995) built a
26-sided polygonal room with two interior points that do not light each other, and asked how few sides such a room
can have. Castro (1997) found a simple 24-gon. De Winter and Tokarsky (arXiv:2611.13226, 2026) proved that 24 is the
least for the rooms built by Tokarsky's method on the isosceles right triangle tiling, 34 on the square tiling, and
asked whether a simple polygon with fewer than 24 sides can do it. Rooms with 22 sides were known only with a hole
touching the outer wall (Tokarsky, Thomson, Wolecki). Wolecki also reports an unpublished 22-sided example of
Monteil, whose shape has not been published.

**Theorem.** The simple polygon made of the 15 unit squares in the picture, with 22 sides, contains the interior
points P = (0, 0) and Q = (2, 2), and no light path in the room joins them.

The room is a union of unit squares, but six grid points on its walls are not corners, so Tokarsky's method does not
apply. Instead each square gets one of five letters, and crossing or bouncing off a grid line changes a ray's letter
by a fixed transposition that depends only on the line's direction and parity. At the four passable wall points
with an odd coordinate all squares have one letter, and a half-turn about such a point shows that a ray keeps its
class, {A, B} or {D, E}, from one even grid point to the next. P lies in class {A, B} and Q in class {D, E}.

Preprint v1, 14 December 2026; not peer reviewed.
The room and the proof were found by Codex (OpenAI) in a search directed by the author. Claude (Anthropic) checked
the proof line by line, wrote the verification code, which shares no code with Codex's, and did the literature
search and the exposition. The author is responsible for the content.

## Contents

- `paper/simple-22gon-invisible-points.tex`, `.pdf`: the note (4 pages).
- `verify/verify_room22.py`: exact checks of every finite claim in the note. It reads the room and the colouring
  from the TeX source, then checks that the polygon is simple with 22 sides, the 15 squares, that P and Q are
  interior, Lemma 2 (the colouring rule on all 60 square sides), Lemma 3 (the eight passable points and their
  colours), the class separations, and Remark 3's ray trace with a positive control. Exits nonzero on the first
  failure. Runs in under a second.
- `verify/mutants.toml`, `verify/mutate.py`: 11 planted wrong claims (side count, squares, edges, an altered room,
  colour, transposition, table entry, passable set, moved P or Q, an unreachable control); each must make the
  checks fail. A timeout or crash counts as a failure of the suite, not a rejection.
- `verify/visual.py`: draws `visual.svg` from the same data.
- `verify/reproduce.sh`: runs all of the above and stops at the first failure.

## Reproduce

```
sh verify/reproduce.sh
```

Python 3.11 or later, standard library only.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS) and the code under the [MIT licence](../LICENSE-CODE).
