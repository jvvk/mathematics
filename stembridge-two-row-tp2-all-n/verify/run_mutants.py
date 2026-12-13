"""Mutation harness: each planted-error variant mut_*.py must exit 3 (a mathematical failure) and report
its expected diagnostic. A crash, timeout or pass counts as not caught. Exit 0 iff all are caught."""
import pathlib, subprocess, sys
HERE = pathlib.Path(__file__).resolve().parent
EXPECT = {"expo": "SUM", "feastight": "F1", "nestrev": "nest", "norewind": "MAP", "recon": "RECON",
          "rectshrink": "WT", "sandwich": "SANDWICH", "sum": "SUM"}
missed = 0
for m, d in EXPECT.items():
    try:
        r = subprocess.run([sys.executable, str(HERE / f"mut_{m}.py"), "6"], capture_output=True, text=True, timeout=600)
        ok = r.returncode == 3 and f"'{d}" in r.stdout
    except subprocess.TimeoutExpired:
        ok = False
    print(("caught  " if ok else "MISSED  ") + f"{m} ({d})")
    missed += not ok
sys.exit(1 if missed else 0)
