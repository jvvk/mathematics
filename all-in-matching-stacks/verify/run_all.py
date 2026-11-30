"""Run every check; exits nonzero if any fails. Needs Python 3.11+ and a C++17 compiler (c++).
1. check_certificate.py: rebuild the certificate and compare with faces.txt.gz; Python re-evaluation of 300 faces.
2. independent/ (Codex, shares no code with certificate/): verify_cover.py (exact partition of the rectangle) and
   verify_margins.cpp (every margin recomputed); test_cover_failures.py (corrupted logs are rejected)."""
import gzip, os, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))

def run(cmd, cwd, want=None):
    print("==", " ".join(cmd), flush=True)
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    out = (p.stdout + p.stderr).strip(); print((p.stdout.strip() or out).splitlines()[-1] if out else "")
    if p.returncode or (want and want not in out): sys.exit(f"{' '.join(cmd)} FAILED")

run([sys.executable, "check_certificate.py"], HERE)
with tempfile.TemporaryDirectory() as tmp:
    for f in os.listdir(os.path.join(HERE, "independent")):
        src = os.path.join(HERE, "independent", f)
        if os.path.isfile(src): shutil.copy(src, tmp)
    with open(os.path.join(tmp, "faces.txt"), "w") as out: out.write(gzip.open(os.path.join(HERE, "faces.txt.gz"), "rt").read())
    run(["c++", "-O3", "-std=c++17", "-o", "verify_margins", "verify_margins.cpp"], tmp)
    run(["./verify_margins", "faces.txt", "margins.tsv"], tmp, "nonpositive=0 below_claimed=0 differ=0")
    run([sys.executable, "verify_cover.py", "faces.txt"], tmp, "COVER PASS")
    run([sys.executable, "test_cover_failures.py"], tmp, "COVER CORRUPTION TESTS PASS")
print("all checks passed")
