"""Run every check in this folder (exits nonzero on any failure).
  python3 run_all.py            # solver to 160 pawns, cross-check, audit, target; about a minute
  python3 run_all.py --full     # also T = 320, the move-elimination check to 30 pawns and the Z3 certificate (about 15 minutes)
"""
import subprocess, sys, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
def run(cmd, **kw):
    print("$", " ".join(map(str, cmd)), flush=True)
    r = subprocess.run(cmd, cwd=kw.get("cwd", HERE), capture_output=True, text=True)
    if r.returncode != 0: sys.exit(f"FAILED {cmd}\n{r.stdout[-2000:]}\n{r.stderr[-2000:]}")
    return r.stdout
tmp = Path(tempfile.mkdtemp())
run(["c++", "-O2", "-std=c++17", "-o", tmp / "cores", "cores.cpp"])
for T in ([160, 320] if "--full" in sys.argv else [160]):
    P = tmp / f"P{T}.txt"
    P.write_text(run([tmp / "cores", str(T)]))
    S = {tuple(l.split()) for l in P.read_text().splitlines()}
    dmax = (T - 9) // 2
    assert all(("777", "0", "0", str(d)) in S for d in range(0, dmax + 1, 2)), "F3 + D(even) not P"
    assert not any(("777", "0", "0", str(d)) in S for d in range(1, dmax + 1, 2)), "F3 + D(odd) unexpectedly P"
    print(f"T = {T}: F3 + D_d is P for every even d <= {dmax - dmax % 2} and for no odd d <= {dmax}")
    print(run([sys.executable, "audit_Q.py", str(T), P]).strip().splitlines()[-1])
print(run([sys.executable, "crosscheck.py", "18", tmp / "P160.txt"]).strip())
if "--full" in sys.argv:
    print(run([sys.executable, "check_reply.py", "30"], cwd=HERE / "certificate").strip().splitlines()[-1])
if "--full" in sys.argv:
    out = run([sys.executable, "checker.py"], cwd=HERE / "certificate")
    assert "CERTIFICATE PASS" in out, out[-1500:]
    print("Z3 certificate: CERTIFICATE PASS")
print("ALL CHECKS PASSED")
