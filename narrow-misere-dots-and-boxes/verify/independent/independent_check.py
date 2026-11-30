"""Run Codex's independent programs and require the stated values (exits 1 otherwise).
check.cpp (written without reading the author's code): unrestricted optimum n <= 8, and every P2 move and every
permitted P1 choice of the stated strategy for n <= 9, with assertions on the invariants and the potential.
raw_solver.py: labelled-edge minimax, n <= 6.   Usage: python3 independent_check.py [check.cpp] [raw_solver.py]"""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
args = sys.argv[1:]  # optional replacement files (used by the mutation suite): a .cpp for check.cpp, a .py for raw_solver.py
src = next((a for a in args if a.endswith(".cpp")), os.path.join(HERE, "check.cpp"))
raw_src = next((a for a in args if a.endswith(".py")), os.path.join(HERE, "raw_solver.py"))
def fail(msg): print(f"FAIL: {msg}"); sys.exit(1)   # a value or assertion failure: the claim is rejected
def error(msg): print(f"ERROR: {msg}"); sys.exit(3)  # a crash or resource failure: says nothing about the claim
with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp, "check")
    if subprocess.run(["c++", "-O2", "-std=c++17", "-o", exe, src]).returncode: print("ERROR: compile"); sys.exit(3)
    p = subprocess.run([exe, "all"], capture_output=True, text=True)
out = p.stdout; print(out.strip().splitlines()[-1] if out.strip() else p.stderr[-300:])
if p.returncode and re.search(r"Assertion failed|Assertion .*failed", p.stderr): fail(f"assertion in check.cpp: {p.stderr.strip()[-200:]}")
if p.returncode: error(f"check.cpp exited {p.returncode} without an assertion diagnostic")
opt = {int(n): int(v) for n, v in re.findall(r"OPT n=(\d+) value=(\d+)", out)}
strat = {int(n): (int(w), int(b)) for n, w, b in re.findall(r"STRATEGY n=(\d+) worst=(\d+) bound=(\d+)", out)}
if sorted(opt) != list(range(1, 9)) or any(v != (n - 1) // 4 for n, v in opt.items()): fail(f"optimum values {opt}")
if sorted(strat) != list(range(1, 10)) or any(w != (n - 1) // 4 or b != (n - 1) // 4 for n, (w, b) in strat.items()):
    fail(f"strategy worst cases {strat}")
q = subprocess.run([sys.executable, raw_src], capture_output=True, text=True)
raw = {int(n): int(v) for n, v in re.findall(r"RAW n=(\d+) value=(\d+)", q.stdout)}
if q.returncode: error(f"raw_solver.py exited {q.returncode}: {q.stderr.strip()[-200:]}")
if sorted(raw) != list(range(1, 7)) or any(v != (n - 1) // 4 for n, v in raw.items()): fail(f"raw values {raw}")
print("INDEPENDENT CHECK PASSED: optimum n<=8, strategy n<=9, labelled-edge minimax n<=6")
