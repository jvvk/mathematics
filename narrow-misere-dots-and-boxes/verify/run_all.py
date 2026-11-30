"""Run every check; exits nonzero if any fails. Needs Python 3.11+ and a C++17 compiler (c++).
1. solve.cpp: exact values F(n) = floor((n-1)/4) and misère margins n - 2 floor((n-1)/4), n <= 10.
2. brute.py: full-edge-set brute force, n <= 6.
3. strategy.cpp: the paper's strategy against every P2, n <= 10: Lemma 4 invariants, Lemma 6 on every turn,
   no Phase II completion, worst case floor((n-1)/4).
4. formula.cpp: the exact value equals the normal-position formula at every position the strategy meets, n <= 9.
5. independent/independent_check.py: Codex's programs (no shared code)."""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
def run(cmd, want):
    print("==", " ".join(cmd), flush=True)
    p = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
    out = (p.stdout + p.stderr).strip(); print(out.splitlines()[-1] if out else "")
    if p.returncode or want not in out: sys.exit(f"{' '.join(cmd)} FAILED")
with tempfile.TemporaryDirectory() as tmp:
    for name in ("solve", "strategy", "formula", "solve_packed"):
        if subprocess.run(["c++", "-O2", "-std=c++17", "-o", os.path.join(tmp, name), os.path.join(HERE, name + ".cpp")]).returncode:
            sys.exit(f"compile {name} FAILED")
    run([os.path.join(tmp, "solve"), "10"], "SOLVE PASSED")
    run([sys.executable, "brute.py", "6"], "BRUTE PASSED")
    run([os.path.join(tmp, "strategy"), "10"], "STRATEGY CHECK PASSED")
    run([os.path.join(tmp, "formula"), "9"], "FORMULA CHECK PASSED")
    run([os.path.join(tmp, "solve_packed"), "9"], "PACKED PASSED")
run([sys.executable, os.path.join("independent", "independent_check.py")], "INDEPENDENT CHECK PASSED")
print("all checks passed")
