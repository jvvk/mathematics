"""Claude: planted bad results that validate.py must reject (run: python3 validate_selftest.py; exit 0 = all rejected)."""
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
T = tempfile.mkdtemp()
for f in ("rt4_high_local.json", "rt4_high_smallf.json", "rt2b_switch.json"):
    shutil.copy(os.path.join(HERE, f), T)


def w(n, d):
    json.dump(d, open(os.path.join(T, n), "w"))
    return n


cases = [w("x_empty.json", {}), w("x_c2.json", {"C2 fails": [[0.66, 0, "x"]], "ok": True}),
         w("x_triple.json", {"A 1-2": [5, [], 1]}), w("x_total.json", {"total": [10, 2]}),
         w("x_str.json", {"a": ["0.1", "0.2", "escape fail"]}), w("x_none.json", {"a": [3, None]})]
sm = json.load(open(os.path.join(HERE, "rt4_high_smallf.json")))
sm["control Z M^2 x .999 fails"] = False
cases.append(w("rt4_high_smallf.json", sm))
d = json.load(open(os.path.join(HERE, "direct_sweep.json")))
d.pop(sorted(d)[5])
cases.append(w("direct_sweep.json", d))
d = json.load(open(os.path.join(HERE, "mid_switch_controls.json")))
cases.append(w("mid_switch_controls.json", {k: v for k, v in d.items() if "relax" not in k}))
bad = []
for c in cases:
    r = subprocess.run([sys.executable, os.path.join(HERE, "validate.py"), os.path.join(T, c)], capture_output=True, text=True)
    print(c, "rejected" if r.returncode == 1 else "ACCEPTED", r.stdout.strip().splitlines()[0][:100])
    if r.returncode != 1:
        bad.append(c)
r = subprocess.run([sys.executable, "-O", os.path.join(HERE, "validate.py"), os.path.join(HERE, "rt1_rigorous.json")])
print("-O", "rejected" if r.returncode == 1 else "ACCEPTED")
bad += [] if r.returncode == 1 else ["-O"]
shutil.rmtree(T)
print("ALL REJECTED" if not bad else f"NOT REJECTED: {bad}")
sys.exit(1 if bad else 0)
