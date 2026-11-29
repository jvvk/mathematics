"""Run the checks of the prism note: Claude's orient.py, direct_blocks.py (with ring.py), chrom_ie.py and lazywalk.py,
and Codex's codex_check.py, written from the paper alone (it shares no code with the others). Exit non-zero on any
failure."""
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
for script, args in (("orient.py", ["6"]), ("direct_blocks.py", ["7"]), ("chrom_ie.py", []), ("lazywalk.py", []),
                     ("codex_check.py", ["--max-n", "7"])):
    r = subprocess.run([sys.executable, "-I", os.path.join(here, script), *args], capture_output=True, text=True)
    print(f"== {script}: exit {r.returncode}\n" + "\n".join(r.stdout.strip().splitlines()[-2:]))
    if r.returncode:
        print(r.stderr.strip())
        sys.exit(r.returncode)
print("ALL VERIFICATION PASSED")
