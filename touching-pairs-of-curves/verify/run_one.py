"""Mutation-suite dispatcher: run one (possibly mutated) verify script with its usual arguments."""
import subprocess
import sys
import tempfile
from pathlib import Path

f = Path(sys.argv[1]).resolve()
stem = f.stem.replace("Mut", "")
with tempfile.TemporaryDirectory() as tmp:
    args = {"full_diagrams": ["2", "5"], "certificate": [f"{tmp}/a.json"], "closure": [f"{tmp}/b.json"]}.get(stem, [])
    if stem == "restrictions":
        subprocess.run([sys.executable, "-I", str(f.parent / "closure.py"), f"{tmp}/b.json"], check=True,
                       capture_output=True)
        args = [f"{tmp}/b.json"]
    sys.exit(subprocess.run([sys.executable, "-I", str(f), *args]).returncode)
