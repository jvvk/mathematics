"""Run every check in this folder; exits nonzero if any fails. Needs Python 3.11+ and a C++17 compiler (c++)."""
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(cmd: list[str]) -> None:
    print("==", " ".join(cmd), flush=True)
    if subprocess.run(cmd, cwd=HERE).returncode:
        sys.exit(f"{' '.join(cmd)} FAILED")


run([sys.executable, "certificate.py"])
run([sys.executable, "independent_order_check.py"])
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / "independent_check")
    run(["c++", "-O2", "-std=c++17", "-o", exe, "independent_check.cpp"])
    run([exe])
print("all checks passed")
