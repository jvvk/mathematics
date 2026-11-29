"""Run both checks; exit nonzero if either fails."""
import subprocess
import sys
from pathlib import Path

if not __debug__:
    sys.exit("refusing to run under python -O")

here = Path(__file__).resolve().parent
codes = [subprocess.run([sys.executable, "-I", str(here / f)]).returncode
         for f in ("check_random_exact.py", "check_grid_exhaustive.py")]
sys.exit(1 if any(codes) else 0)
