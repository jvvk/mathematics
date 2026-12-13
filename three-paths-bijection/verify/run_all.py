"""Run every verification program; exit nonzero if any fails.

  independent.py 6   Claude's check from the text of the note (m + n <= 6, about 20 s)
  circles.py         Codex's readable maps, fibre counts, m + n <= 5 (about 5 s)
  verify.cpp 8       Codex's bit-string check of both compositions and the codomain, m + n <= 8 (seconds);
                     full.txt records the run to m + n <= 10 (931,964,002 objects per side)
"""
import os
import subprocess
import sys
import tempfile

if not __debug__:
    sys.exit("refusing to run under python -O")
here = os.path.dirname(os.path.abspath(__file__))


def run(cmd: list, name: str) -> None:
    print(f"== {name}", flush=True)
    r = subprocess.run(cmd, cwd=here)
    if r.returncode:
        sys.exit(f"{name} FAILED (exit {r.returncode})")


run([sys.executable, "independent.py", "6"], "independent.py")
run([sys.executable, "circles.py"], "circles.py")
with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp, "verify")
    run(["c++", "-std=c++17", "-O3", "verify.cpp", "-o", exe], "compile verify.cpp")
    run([exe, "8"], "verify.cpp 8")
print("ALL VERIFICATION PASSED")
