"""Plant one error at a time in triangle.cpp and check how the program then fails. Takes about a minute.

Each mutant must fail in the way stated for it:
  check       one of the program's own checks prints FAIL (exit status 1);
  unfinished  boxes are left after MAXBOXES boxes, more than the correct program needs for any part (exit status 1).
The second is a failure to prove, not a refutation. A crash, a time-out or any other output is an error of this harness and not a rejection."""
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

SOURCE = pathlib.Path(__file__).with_name("triangle.cpp").read_text()
MUTANTS = {
    "search box too small (c1 <= 1/2)": ("C1_MAX = .6668", "C1_MAX = .5001", "check"),
    "weights cut too early": ("W_MAX = .4095", "W_MAX = .4", "check"),
    "no central box": ("if (central) return CENTRAL;", "", "unfinished"),
    "smaller target value": ("LAM0 = third + artanh * third;", "LAM0 = third + artanh * third - Interval(.0005);", "check"),
    "wrong sign in the corner share": ("+ wab + wbb * (q0 * g2", "- wab + wbb * (q0 * g2", "check"),
    "first moment of the wrong integral": ("p1 * (k1 - h1)", "p1 * h1", "check"),
    "derivative of the edge integral with the wrong sign": ("Interval d = -rangeD", "Interval d = rangeD", "check"),
    "wrong entry in the Gram matrix": ("v[i].p[j] = -(c[k]", "v[i].p[j] = -(c[j]", "unfinished"),
}
MAXBOXES, CENTRE = 15000, 17  # the correct program needs at most 12982 boxes for a part; part 17 holds the central box
PARTS = [CENTRE] + [p for p in range(32) if p != CENTRE]


def build(source: str, folder: str) -> str:
    src, exe = pathlib.Path(folder, "m.cpp"), pathlib.Path(folder, "m")
    src.write_text(source)
    subprocess.run(["c++", "-O2", "-std=c++17", "-ffp-contract=off", "-o", exe, src], check=True, capture_output=True)
    return str(exe)


def outcome(exe: str, part: int) -> tuple[str, str]:
    try:
        r = subprocess.run([exe, str(part), "32", str(MAXBOXES)], capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        return "harness error", "time-out"
    last = (r.stdout.strip().splitlines() or [""])[-1]
    if r.returncode == 0 and last.endswith("left 0: DONE"):
        return "done", last
    if r.returncode == 1 and last.startswith("FAIL: "):
        return "check", last
    if r.returncode == 1 and re.search(rf"boxes {MAXBOXES}, .*left [1-9]\d*: UNFINISHED$", last):
        return "unfinished", last
    return "harness error", f"exit status {r.returncode}: {last or r.stderr.strip()[-100:]}"


def run(item: tuple[str, tuple[str, str, str]]) -> tuple[str, str, str, str]:
    name, (old, new, expected) = item
    if SOURCE.count(old) != 1:
        return name, expected, "harness error", f"{SOURCE.count(old)} matches in the source"
    with tempfile.TemporaryDirectory() as d:
        exe = build(SOURCE.replace(old, new), d)
        for part in PARTS:
            kind, why = outcome(exe, part)
            if kind != "done":
                return name, expected, kind, why
    return name, expected, "done", "all parts DONE"


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        kind, why = outcome(build(SOURCE, d), CENTRE)
        if kind != "done" or "central 1" not in why:
            print("CONTROL FAILS:", why)
            return 1
        print("control: the correct program finishes |", why)
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(run, MUTANTS.items()))
    bad = 0
    for name, expected, kind, why in results:
        good = kind == expected
        bad += not good
        print("rejected" if good else f"NOT AS EXPECTED ({kind}, expected {expected})", "|", name, "|", why)
    print(f"{len(results) - bad}/{len(results)} mutants fail as stated: {sum(k == "check" for _, _, k, _ in results)} by a check, {sum(k == "unfinished" for _, _, k, _ in results)} unfinished")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
