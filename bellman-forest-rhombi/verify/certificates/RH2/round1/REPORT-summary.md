I obtained a **computer-assisted proof for every angle in \([9.75^\circ,60^\circ]\)**, including both endpoints. The earlier 45°–60° claim is correct, and its formula extends down to approximately \(40.955198^\circ\).

[Complete mathematical report](./REPORT.md) · [Download proof, verification code and certificates](./rhombus-proof.zip)

## 1. Results

For \(9.75^\circ\le\alpha\le30^\circ\), the exact answer is

\[
\boxed{
E(R_\alpha)=
\frac{2\sin\alpha}{\cos(30^\circ-\alpha/2)}
}
\]

A shortest path consists of two successive sides of an equilateral triangle.

For larger angles, I obtained a piecewise formula involving elementary functions and a uniquely specified scalar root. The shortest paths change shape at the following angles.

| Angle range | Shortest path |
|---|---|
| 9.75°–30° | Equilateral V |
| 30°–36.374099° | Four straight segments |
| 36.374099°–40.955198° | Straight segments and circular arcs |
| 40.955198°–45.942754° | Tangent segments and circular arcs |
| 45.942754°–60° | Same construction with a central horizontal join |

The report gives the exact defining equations for every transition and the coordinates of each construction.

## 2. Computed values

| \(\alpha\) | Certified escape length |
|---:|---:|
| 10° | 0.383199129812 |
| 20° | 0.727940468532 |
| 30° | 1.035276180410 |
| 35° | 1.194342923248 |
| 38° | 1.278047867540 |
| 40° | 1.330361755346 |
| 45° | 1.452695351850 |
| 46° | 1.475809550598 |
| 50° | 1.562377438849 |
| 60° | 1.732050807569 |

In particular, the proof independently establishes \(E(R_{30^\circ})=\sqrt6-\sqrt2\).

All results hold under both conventions concerning reflections, by the reflection symmetry of the rhombus.

## 3. Proof and verification

The main new ingredient below 30° is a connectedness argument guaranteeing pairs of good projection directions exactly \(\alpha\) apart. This reduces the universal lower bound to a six-direction inequality, which I certified using interval arithmetic and interpolation.

Above 30°, a projection measure combining point masses and continuous angular intervals gives matching lower bounds for the constructed paths.

Both verification programs completed successfully, and I reproduced their recorded outputs.

- [Parameter and geometry verification](./verify.py) — [output](./verify.txt)
- [Six-direction certificate verification](./pairs.py) — [output](./pairs.txt)
- [Exploratory optimization](./explore.py) — [output](./exploration.txt)

## 4. Remaining problem

For \(0<\alpha<9.75^\circ\), I obtained rigorous two-sided bounds. I also proved that the equilateral V is strictly suboptimal throughout \(0<\alpha\le9.62^\circ\).

The exact optimum below 9.75° remains unresolved. The next step is to optimize the positions of multiple gaps in the required projection directions while constructing a matching lower-bound measure.

The report separates the proved results, finite certificates, numerical experiments and remaining conjectural directions.

VERDICT: PARTIAL
