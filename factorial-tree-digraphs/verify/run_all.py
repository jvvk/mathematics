"""Run the checks of the factorial-tree note: Claude's bijection.py and refinement.py, and Codex's codex_check.py,
written from the paper alone (it shares no code with the other two). Exit non-zero on any failure."""
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
for script, args in (("bijection.py", ["7"]), ("refinement.py", ["6"]), ("codex_check.py", ["--max-n", "8"])):
    r = subprocess.run([sys.executable, "-I", os.path.join(here, script), *args], capture_output=True, text=True)
    print(f"== {script}: exit {r.returncode}\n" + "\n".join(r.stdout.strip().splitlines()[-2:]))
    if r.returncode:
        print(r.stderr.strip())
        sys.exit(r.returncode)
print("ALL VERIFICATION PASSED")
