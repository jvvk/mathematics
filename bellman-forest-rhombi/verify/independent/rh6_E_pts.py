"""Checkpointed spot evaluation of (S) with my general P (rh6_E.f) near Codex's minimiser.

Each point's value is saved to progress_rh6_E_pts_<deg>.json as it finishes; reruns skip finished points.
Usage: rh6_E_pts.py <deg> [status]
"""

from __future__ import annotations

import json
import math
import random
import sys
from pathlib import Path

from rh6_E import f
from rh6_P import SAMPLES

HERE = Path(__file__).resolve().parent


def main() -> int:
    deg = sys.argv[1]
    En, m0, _ = SAMPLES[deg]
    prog_file = HERE / f"progress_rh6_E_pts_{deg}.json"
    prog = json.loads(prog_file.read_text()) if prog_file.exists() else {}
    pts = [(m0, 0.0), (m0 - 0.004, 0.0), (m0 + 0.004, 0.0), (m0, 0.005), (m0 - 0.012, 0.0), (m0 + 0.012, 0.0)]
    if len(sys.argv) > 2:
        print(f"{len(prog)}/{len(pts)} done; Codex {En:.13f}")
        for k, v in prog.items():
            print(f"  {k}: {v:.13f} ({v - En:+.2e})")
        return 0
    a = math.radians(float(deg))
    for m, z in pts:
        key = f"m={m:.10f} z={z:.3f}"
        if key in prog:
            continue
        v = f(a, m, z, random.Random(7))
        prog[key] = v
        prog_file.write_text(json.dumps(prog, indent=1))
        print(f"{key}: {v:.13f} ({v - En:+.2e})", flush=True)
    low = min(prog.values())
    print(f"min {low:.13f} vs Codex {En:.13f}: diff {low - En:+.2e}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
