"""Compile triangle.cpp, run all 32 parts and check them. Exit status 0 only if every part finished and the totals are those of Table 1.

Usage: python3 run.py [PROCESSES]      (about three CPU minutes)"""
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE, PARTS = pathlib.Path(__file__).resolve().parent, 32
FLAGS = ["-O2", "-std=c++17", "-ffp-contract=off"]
LINE = re.compile(r"^part (\d+)/32: boxes (\d+), discarded: domain (\d+) vertex (\d+) value (\d+) equations (\d+) central (\d+); left 0: DONE$", re.M)
TABLE = {"boxes": 184848, "domain": 12590, "vertex": 50816, "value": 16428, "equations": 16623, "central": 1}


def fail(why: str) -> None:
    sys.exit("FAIL: " + why)


def main() -> None:
    with tempfile.TemporaryDirectory() as d:
        exe = str(pathlib.Path(d, "triangle"))
        subprocess.run(["c++", *FLAGS, "-o", exe, str(HERE / "triangle.cpp")], check=True)
        for bad in (["32", "32"], ["-1", "32"], ["0", "0"], ["x", "32"], ["0"], ["0", "32", "99999999999999999999"]):
            if subprocess.run([exe, *bad], capture_output=True).returncode != 2:
                fail(f"arguments {bad} were accepted")
        with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as pool:
            runs = list(pool.map(lambda i: subprocess.run([exe, str(i), str(PARTS)], capture_output=True, text=True, timeout=1800), range(PARTS)))
    rows = []
    for i, r in enumerate(runs):
        found = LINE.findall(r.stdout)
        print(r.stdout.strip())
        if r.returncode != 0 or len(found) != 1 or int(found[0][0]) != i:
            fail(f"part {i} did not finish (exit status {r.returncode})")
        rows.append([int(x) for x in found[0][1:]])
    total = dict(zip(TABLE, map(sum, zip(*rows))))
    if total != TABLE:
        fail(f"totals {total} differ from Table 1")
    print(f"all {PARTS} parts DONE; totals {total}")


if __name__ == "__main__":
    main()
