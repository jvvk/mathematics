"""Outcome check for verification scripts, for use under mutate.py with fail_pattern = '^GOLDCHECK-REJECTED: '.

    python3 goldcheck.py <script.py> <golden.out> [--write] [script arguments ...]
    python3 goldcheck.py <script.py> - [script arguments ...]      (no golden: the script's own checks only)

Runs <script.py> (in its own folder) and compares its stdout with <golden.out>, after removing timings.
Three distinct statuses (referee fix rounds 2026-12-13):
  0  PASS: the script exited 0 and its outcome equals the golden transcript (or there is no golden).
  1  REJECTED: the script completed and its outcome differs from the golden transcript, or one of the
     script's own assertions failed (AssertionError), or its own outcome check printed FAIL and exited 1.
     Only this status prints a line starting "GOLDCHECK-REJECTED: ", which the suite's anchored fail_pattern
     matches; mutate.py counts a rejection only for a nonzero exit together with such a line. Any text the
     script itself printed is scrubbed of that marker before goldcheck echoes it.
  3  CRASH: any other exception, a signal, a nonzero exit without FAIL, or a timeout. Inconclusive: mutate.py
     sees a nonzero exit without the fail marker and reports INCONCLUSIVE, and a crashing control stops the suite.
--write regenerates the golden file from a normal run (used once for the control run).
Side files: every run gets a fresh temporary directory in the environment variable CHECK_SIDE_DIR; scripts that
write side files (s18.py, c20gen.py) write them there, so a mutant run never overwrites an archived file."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

TIMING = [
    re.compile(p)
    for p in (
        r"\(\d+(\.\d+)? ?s\)",
        r"\b\d+(\.\d+)? s\b",
        r"\b\d+(\.\d+)?s\b",
        r"in \d+(\.\d+)? (seconds|s)",
        r"\b\d+ ms\b",
    )
]


def norm(text: str) -> list[str]:
    out = []
    for ln in text.splitlines():
        for p in TIMING:
            ln = p.sub("<t>", ln)
        ln = ln.rstrip()
        if ln:
            out.append(ln)
    return out


MARK = "GOLDCHECK-REJECTED: "


def scrub(text: str) -> str:
    return text.replace("GOLDCHECK-REJECTED", "goldcheck-rejected")


def main() -> int:
    script, golden = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    if not script.is_file() or (sys.argv[2] != "-" and "--write" not in sys.argv and not golden.is_file()):
        print("CRASH: missing script or golden file (inconclusive)")
        return 3
    with tempfile.TemporaryDirectory(prefix="goldcheck-") as side:
        try:
            r = subprocess.run(
                [sys.executable, script.name] + [x for x in sys.argv[3:] if x != "--write"],
                cwd=script.parent,
                capture_output=True,
                text=True,
                timeout=3000,
                env={**os.environ, "CHECK_SIDE_DIR": side},
            )
        except subprocess.TimeoutExpired:
            print("CRASH: timeout (inconclusive)")
            return 3
    if r.returncode != 0:
        last = [ln for ln in r.stderr.strip().splitlines() if ln.strip()][-1:] or [""]
        if r.returncode == 1 and last[0].startswith("AssertionError"):
            print(f"{MARK}assertion failed in the script: {scrub(last[0][:300])}")
            return 1
        fail = [ln for ln in r.stdout.splitlines() if re.match(r"FAIL\b", ln)]
        if r.returncode == 1 and fail and not r.stderr.strip():
            print(f"{MARK}the script's own outcome check failed: {scrub(fail[0][:300])}")
            return 1
        print(f"CRASH: exit {r.returncode} (inconclusive)\n{scrub(r.stderr[-1500:])}")
        return 3
    if "--write" in sys.argv:
        golden.write_text(r.stdout)
        print(f"golden written: {golden.name} ({len(norm(r.stdout))} lines)")
        return 0
    if sys.argv[2] == "-":
        print("PASS: script exited 0 (no golden comparison)")
        return 0
    a, b = norm(r.stdout), norm(golden.read_text())
    if a == b:
        print(f"SAME outcome as {golden.name} ({len(a)} lines)")
        return 0
    diff = [(i, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y][:3]
    print(f"{MARK}different outcome from {golden.name}: lines {len(a)} vs {len(b)}; first differences {scrub(str(diff))}")
    return 1


if __name__ == "__main__":
    sys.exit(main())
