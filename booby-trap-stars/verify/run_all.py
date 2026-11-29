"""Run every check in this folder; exits nonzero if any fails."""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
for cmd in (["certificate.py"], ["independent_check.py", "lemma"], ["independent_check.py", "grid"],
            ["independent_check.py", "edge"], ["boundaries.py"]):
    print("==", " ".join(cmd), flush=True)
    if subprocess.run([sys.executable, str(HERE / cmd[0]), *cmd[1:]], cwd=HERE).returncode:
        sys.exit(f"{' '.join(cmd)} FAILED")
print("all checks passed")
