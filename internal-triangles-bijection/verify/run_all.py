"""Run the checks of the internal-triangles note: Claude's bijection.py, polygon_bijection.py, polygon_inverse.py and
triangulations_check.py and dz_compare.py (the specialised Dershowitz-Zaks bijection), and Codex's codex_check.py, written from the paper alone (it shares no code with the others).
Exit non-zero on any failure."""
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
for script, args in (("triangulations_check.py", []), ("bijection.py", []), ("polygon_bijection.py", []),
                     ("polygon_inverse.py", []), ("dz_compare.py", ["9"]),
                     ("codex_check.py", ["--max-n", "12"])):
    r = subprocess.run([sys.executable, "-I", os.path.join(here, script), *args], capture_output=True, text=True)
    print(f"== {script}: exit {r.returncode}\n" + "\n".join(r.stdout.strip().splitlines()[-2:]))
    if r.returncode:
        print(r.stderr.strip())
        sys.exit(r.returncode)
print("ALL VERIFICATION PASSED")
