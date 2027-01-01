# Bellman escape from right triangles

[Proof and formulas](proof.md) · [Verification output](checks.log)

Write $t$ for the smaller acute angle. All lengths use hypotenuse one.
The proof establishes the direct-motion escape length when
$\tan t\in[0.564,1/\sqrt3]\cup[0.7,1]$.
It also shows a strict increase if reflections are permitted, except
at the isosceles triangle. I did not determine the increased length.

## How I arrived at the formulas

I used the earlier 30-degree report as a lead for the shape and for
the cyclic ordering of supporting directions. The proof re-establishes
the ordering reduction, derives new weights, and checks every interval
used here. The 45-degree rhombus report suggested looking for continuous
families of active projections when polygon searches kept improving.

First I searched among three-edge paths with vertices $0,v,1,1+v$
in complex coordinates, scaled to escape. I computed the triangle's
three weighted supports at the rotations making a normal perpendicular
to any chord. These include every hull-edge event. The values in
[search.log](search.log) came from `python3 explore.py`.
I then searched four and five independent edges with `python3 more.py`
([extras.log](extras.log)). The Boolean column says whether reflections
are allowed. These are floating searches using NumPy and SciPy, with
no global optimality guarantee. Here are selected direct-motion results.

| $t$ | Three edges, symmetric | Four edges | Five edges |
|---:|---:|---:|---:|
|30°|0.896575472|0.896575490|0.896614936|
|32°|0.905010133|0.930608963|0.902910780|
|35°|0.910070766|0.908819637|0.909330338|
|40°|0.929354980|0.929354985|0.929357789|

The equal turns and lengths at 40° suggested optimizing a common
slope. The two opposite fitting tests then gave the same bound as
the constructed path. At 35° the improvement with four edges and
new active directions suggested replacing the two outer edges
by two tangents and a circular arc each. Holding the two endpoint
contacts fixed turns the third contact equation into a circle.
Optimizing that family in [arc.py](arc.py) gave the following angles
from [arcs.log](arcs.log).

| $t$ | Shallow tangent $a$ | Steep tangent $b$ | Middle inclination |
|---:|---:|---:|---:|
|35°|19.467635°|30.438490°|19.467635°|
|36°|20.727176°|27.819608°|20.727174°|
|37°|21.852369°|25.450901°|21.852362°|

I conjectured the middle inclination equals $a$ and the optimal arc
has uniform projection weights. Integrating these weights gives the
equation $2\sin b+\sin a=\cot(t)\cos a$. This led to the proved
circular branch. The same equation arises by minimizing the straight
zigzag near 30° when the second pair of fitting tests fixes $y=1-c$.
[study.py](study.py) and [weights.log](weights.log) explore that
four-atom calculation. [grid.py](grid.py) searches for auxiliary
weights by linear programming with an iteratively refined directional
grid. The proof checks rational weights afresh and does not rely on
a search optimum.

## Verification

From this folder run these commands with Python assertions enabled.

```
python3 verify.py
python3 near30.py
python3 examples.py
python3 table.py
```

The first three use only Python's standard library. The last uses
SymPy for a redundant check of algebraic identities. The numerical
examples use Machin's formula for $\pi$, the tangent half-angle
identity for arctangents, and sine and cosine series with alternating
remainders bounded by the magnitude of the last retained term.
The endpoint and length displays in `examples.py` check rounding by
interval containment. The parameter boxes printed by `verify.py`
are diagnostics, with outward rounding used in all internal comparisons.

| $t$ | Proved direct length, rounded |
|---:|---:|
|29.5°|0.89427081|
|30°|0.89657547|
|35°|0.90680452|
|36°|0.91061265|
|37°|0.91497810|
|38°|0.91979047|
|39°|0.92472117|
|40°|0.92935498|
|42°|0.93779951|
|45°|0.94868330|

At 45° the result $3/\sqrt{10}$ agrees with the reciprocal of
the unit-arc cover base $\sqrt{9+\cot^2 45^\circ}/3$ recorded in
the [citation excerpts for Movshovich's Besicovitch triangles extended](https://www.researchgate.net/publication/257564605_Besicovitch_triangles_extended).
The [paper](https://doi.org/10.1007/s10711-011-9648-2) concerns
isosceles triangles. This comparison is the only external lookup.
At 30° doubling the answer gives the earlier report's length in
hypotenuse-two units.

## Limits and next steps

The transition at $k_*$ is intrinsic to the equal-segment construction.
At smaller $k$ one more normal perpendicular to the outer edge lets
that path fit. The outer endpoints $0.7$ and $0.564$ are limits chosen
for the certificates. I have not proved that a path type changes there.
Above 30° the four-atom certificate loses a norm bound when
$(a+b)/2<t$. Below the arc interval, the numerical optimum for the
tangent family eventually hits $b=t$ and the first left band reaches
the up direction. I would try a mass at this limiting contact together
with a continuous band, separating the orders at the opposite end.
Below the near-30° interval the search produces negative weights and
other shapes can improve on the symmetric zigzag. These are obstacles
to extending this proof, not lower bounds outside its range.

For the reflection problem I would optimize simultaneous weights for
both triples of normals, testing asymmetric paths as well. For example
at 40° the five-edge reflection search gave 0.956526426 versus
0.963039027 for the symmetric three-edge search. Neither value is
certified optimal.
