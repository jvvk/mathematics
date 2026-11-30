"""Rebuild the certificate from scratch and compare it with the stored log faces.txt.gz.
Usage: python3 check_certificate.py [fastcert.cpp]  (default certificate/fastcert.cpp). Exits nonzero on any failure.
Steps: compile the evaluator; run certificate/drive_clean.py on (0,1) x (2^-14, 32) in a temporary folder, stopping at
the first failed face or once the splits exceed the number of logged faces; require 0 fails
and a face log identical to faces.txt.gz; re-evaluate 300 random logged faces with the slower Python evaluator
certificate/cert.py (check) and require identical margins."""
import gzip, json, os, random, subprocess, sys, tempfile
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "certificate"))
from cert import check  # noqa: E402

def need(ok, what):
    if not ok: sys.exit(f"FAIL: {what}")

def infra(what):  # not a verdict on the certificate: compile error, evaluator crash, driver exception
    print(f"ERROR: {what}"); sys.exit(3)

old = gzip.open(os.path.join(HERE, "faces.txt.gz"), "rt").read()
rows = old.splitlines()
src = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "certificate", "fastcert.cpp")
with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp, "fastcert")
    if subprocess.run(["c++", "-O2", "-std=c++17", "-o", exe, src]).returncode != 0: infra("compile")
    run = os.path.join(tmp, "run")
    p = subprocess.run([sys.executable, os.path.join(HERE, "certificate", "drive_clean.py"), run],
                       env=dict(os.environ, FASTCERT=exe, STOP_ON_FAIL="1",
                                MAX_SPLITS=str(len(rows))),  # an identical rebuild splits fewer times than it logs faces
                       capture_output=True, text=True, timeout=3600)
    last = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else p.stderr[-500:]
    print(last)
    if p.returncode not in (0, 4): infra(f"certificate run exited {p.returncode}: {last[-200:]}")
    need(p.returncode == 0 and last.startswith("DONE") and last.endswith("fails 0"), "certificate run")
    new = gzip.open(os.path.join(run, "faces.txt.gz"), "rt").read()
need(new == old, "rebuilt face log differs from faces.txt.gz")
random.seed(2026)
for line in random.sample(rows, 300):
    d, vs, N, m = line.split(";")
    face = (int(d), [tuple(F(t) for t in v.split(",")) for v in vs.split()])
    got, _ = check(face, int(N), F(1, 6 ** 6))
    need(got == F(m) and got > 0, f"Python re-evaluation differs on {line[:80]}")
print(f"certificate rebuilt identically ({len(rows)} faces); 300 faces re-evaluated in Python: identical margins")
