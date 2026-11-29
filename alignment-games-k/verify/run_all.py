"""Run every check in this folder; exits nonzero if any fails."""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
for script in ("certificate.py", "independent_check.py"):
    print("==", script, flush=True)
    if subprocess.run([sys.executable, str(HERE / script)], cwd=HERE).returncode:
        sys.exit(f"{script} FAILED")
print("all checks passed")
