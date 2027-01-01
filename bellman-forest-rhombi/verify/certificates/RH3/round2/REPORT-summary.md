I obtained a computer-assisted proof for **\(8.05^\circ\le\alpha\le9.75^\circ\)**, including two new transition angles, and a second-order asymptotic expansion as \(\alpha\to0\). Both reflection conventions give the same answer.

[Full research report and proofs](./REPORT.md) · [Complete verification package](./bellman-RH2.zip)

### Exact results

| Angle range | Optimal path |
|---|---|
| \(8.05^\circ\)–\(8.73171960\ldots^\circ\) | Circular arcs with additional corners |
| \(8.73171960\ldots^\circ\)–\(9.62821864\ldots^\circ\) | Circular arcs without those corners |
| \(9.62821864\ldots^\circ\)–\(9.75^\circ\) | Equilateral V |

The report gives the exact implicit formulas for the arc regimes and certified brackets for both transitions. In the V regime,
\[
E(R_\alpha)=\frac{2\sin\alpha}{\cos(30^\circ-\alpha/2)}.
\]

### Thin-rhombus limit

With \(\alpha\) in radians, the proved expansion, displaying rounded coefficients, is
\[
\frac{E(R_\alpha)}{\sin\alpha}
=
2.27829164144044
-0.428006731683797\alpha
+0.190596075806945\alpha^2
+O(\alpha^3).
\]

The limiting constant agrees with Zalgaller's strip constant.

### Verification and remaining gap

All five proof programs passed, covering 1,601 parameter intervals and 41,393 projection-test boxes. The package includes the computational experiments, certificates and verification outputs.

**The exact answer on \(0<\alpha<8.05^\circ\) remains unresolved.** The report gives rigorous bounds there and identifies the obstruction to continuing the arc construction.

VERDICT: PARTIAL
