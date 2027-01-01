# Bellman 30–60–90 calculation

* [solution.md](solution.md) gives the proof and the six finite certificates.
* Run `python3 verify.py` with assertions enabled. This check uses only standard-library rational arithmetic. [verification.txt](verification.txt) is its output, with r2 and r3 denoting square roots of 2 and 3.
* Run `python3 audit.py` for an independent floating-point check of the maxima by deleting either end of an interval, in all 2048 orders, and evaluating the norms by pairwise dot products. This audit is supplementary.
* [explore.py](explore.py) and [pairs.log](pairs.log) are the corrected exploratory search and its output. The search uses NumPy and SciPy.
* [discovery](discovery/) contains exploratory calculations. The first log, invalid-edge-only.log, is superseded because it missed hull edges. The final numerical search for weights is in small.py, using boxes.py to form constraints. No numerical optimizer is needed to verify the proof.
