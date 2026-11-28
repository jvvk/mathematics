"""Run every mutation suite of the Lean project (one TOML per Lean file), resumably.

    python3 run_mutants.py            # run the suites not yet passed, in order; record each result
    python3 run_mutants.py --status   # done/total, failures so far
    python3 run_mutants.py --fresh    # forget recorded results and run everything again

Each suite plants stronger, false variants of the file's claims and checks that every one is rejected by Lean,
and that the untouched file still compiles (the control). A suite passes only if `mutate.py` exits 0. Results go
to mutation-progress.json as each suite finishes, so an interrupted run resumes where it stopped. Full logs of
every check are in mutation-logs/. Run from lean/scripts after `lake build` in lean/.
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROGRESS = HERE / "mutation-progress.json"
SUITES = sorted(HERE.glob("staircase_*.toml"))


def load() -> dict[str, dict]:
    return json.loads(PROGRESS.read_text()) if PROGRESS.exists() else {}


def status(done: dict[str, dict]) -> None:
    passed = [s for s, r in done.items() if r["rc"] == 0]
    failed = [s for s, r in done.items() if r["rc"] != 0]
    print(f"{len(passed)}/{len(SUITES)} suites passed; failed: {failed or 'none'}")
    for s in failed:
        print(f"  {s}: {done[s]['last']}")


def main() -> None:
    if "--fresh" in sys.argv and PROGRESS.exists():
        PROGRESS.unlink()
    done = load()
    if "--status" in sys.argv:
        status(done)
        return
    for suite in SUITES:
        if done.get(suite.name, {}).get("rc") == 0:
            continue
        t0 = time.monotonic()
        r = subprocess.run(
            [sys.executable, "-I", str(HERE / "mutate.py"), str(suite)],
            cwd=HERE,
            capture_output=True,
            text=True,
        )
        lines = (r.stdout + r.stderr).strip().splitlines()
        done[suite.name] = {
            "rc": r.returncode,
            "last": lines[-1] if lines else "",
            "seconds": round(time.monotonic() - t0),
        }
        PROGRESS.write_text(json.dumps(done, indent=1) + "\n")
        print(
            f"{suite.name}: {'PASS' if r.returncode == 0 else 'FAIL'}: {done[suite.name]['last']}",
            flush=True,
        )
    status(done)
    sys.exit(0 if all(done.get(s.name, {}).get("rc") == 0 for s in SUITES) else 1)


if __name__ == "__main__":
    main()
