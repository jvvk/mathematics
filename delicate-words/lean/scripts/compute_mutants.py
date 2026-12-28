"""Plants wrong constants and gaps in the compiled tables of DelicateCompute and confirms that the checks then return `false`.

    python3 -I delicate_compute_mutants.py [<scratch folder>]

Run after `lake build LeanProofs`, from anywhere. Each mutant is a changed copy of one source file, compiled in the scratch folder;
the project is not touched. Two controls (nothing changed) must return `true`. About a minute, up to four processes."""
import concurrent.futures as cf
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "DelicateCompute"
ORDER = ["Basic", "Numbers", "Cubes"]
MAIN = """import DelicateCompute.Cubes
open DelicateCompute
def main (args : List String) : IO Unit := do
  for a in args do
    let r := match a with
      | "small" => smallOk 24
      | "bridge" => bridgesOk 24 0 250
      | "live" => squaresLiveOk 24
      | "sum" => squaresSumOk 24
      | "scores" => scoresOk 24 46
      | "cube" => cubeSmallOk 13
      | "column" => columnsOk 13 1000 200
      | "places" => placesOk 13 23
      | _ => false
    IO.println (toString r)
"""
# name, file, old text, new text, check, expected answer
MUTANTS = [
    ("control, squares", "Basic", "", "", "small bridge live sum scores", "true"),
    ("control, cubes", "Cubes", "", "", "cube column places", "true"),
    # squares
    ("growth 1.301938 for 1.301939", "Numbers", "* 1000000 ≤ 1301939 * hs", "* 1000000 ≤ 1301938 * hs", "small", "false"),
    ("least weight 0.119 for 0.118", "Numbers", "11800000 ≤", "11900000 ≤", "small", "false"),
    ("bridges at least 0.222 for 0.221", "Numbers", "loC : Nat := 221 *", "loC : Nat := 222 *", "bridge", "false"),
    ("bridges at most 0.224 for 0.225", "Numbers", "hiC : Nat := 225 *", "hiC : Nat := 224 *", "bridge", "false"),
    ("sum over squares below 0.39", "Numbers", "* 10 < 4 * 10 ^ 36", "* 100 < 39 * 10 ^ 36", "sum", "false"),
    ("scores add up to 35.7", "Numbers", "35000 ≤ c.getD", "35700 ≤ c.getD", "scores", "false"),
    ("squares of period 18 left out", "Basic", "let T := if minB p rw then", "let T := if p != 18 && minB p rw then", "small", "false"),
    # cubes
    ("growth 1.45700 for 1.45758", "Cubes", "145758", "145700", "cube", "false"),
    ("lower bound 2.9 for 2.8", "Cubes", "decide (28 * b", "decide (29 * b", "cube", "false"),
    ("upper bound 2.8 for 3", "Cubes", "decide (x ≤ 3 * b)", "decide (10 * x ≤ 28 * b)", "cube", "false"),
    ("upper bound 7 for 20", "Cubes", "decide (x ≤ 20 * b)", "decide (x ≤ 7 * b)", "cube", "false"),
    ("46 good places for 45", "Cubes", "decide (45 ≤", "decide (46 ≤", "places", "false"),
    ("cubes of period 5 left out", "Cubes", "if p != 0 && minC p rw", "if p != 0 && p != 5 && minC p rw", "cube", "false"),
    ("cubes of period 23 left out", "Cubes", "if p != 0 && minC p rw", "if p != 0 && p != 23 && minC p rw", "places", "false"),
    ("a square listed among the cubes", "Cubes", "T.insert 0 (u ++ u ++ u)",
     "(T.insert 0 (u ++ u ++ u)).insert 0 [true, true, false, false]", "cube", "false"),
    ("joining ratio 1 for 0.99", "Cubes", "let a := 99 *", "let a := 100 *", "column", "false"),
]


def sh(cmd: list[str], env: dict | None = None, timeout: int = 300) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, env=env, timeout=timeout)


def run(k: int, scratch: Path, path: str, lean: str, leanc: str) -> tuple[str, bool, str]:
    name, file, old, new, checks, want = MUTANTS[k]
    d = scratch / f"m{k}"
    (d / "DelicateCompute").mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=f"{d}:{path}")
    objs = []
    for m in ORDER:
        text = (SRC / f"{m}.lean").read_text()
        if m == file and old:
            if text.count(old) < 1 or (old != "145758" and text.count(old) != 1):
                return name, False, "text to change not found exactly once"
            text = text.replace(old, new)
            if old == "145758":
                text = text.replace("145757", "145699")
        f = d / "DelicateCompute" / f"{m}.lean"
        f.write_text(text)
        r = sh([lean, "-R", str(d), "-o", str(f.with_suffix(".olean")), "-c", str(d / f"{m}.c"), str(f)], env)
        if r.returncode:
            return name, False, "does not compile: " + r.stdout[-300:]
        objs.append(str(d / f"{m}.c"))
    (d / "Run.lean").write_text(MAIN)
    r = sh([lean, "-R", str(d), "-c", str(d / "Run.c"), str(d / "Run.lean")], env)
    r2 = sh([leanc, "-O3", "-o", str(d / "run"), *objs, str(d / "Run.c")], env)
    if r.returncode or r2.returncode:
        return name, False, "build failed: " + (r.stdout + r2.stderr)[-300:]
    got = sh([str(d / "run"), *checks.split()]).stdout.split()
    return name, got == [want] * len(checks.split()), " ".join(got)


def main() -> None:
    path = sh(["lake", "env", "printenv", "LEAN_PATH"]).stdout.strip()
    lean, leanc = (sh(["lake", "env", "which", x]).stdout.strip() for x in ("lean", "leanc"))
    with tempfile.TemporaryDirectory(dir=sys.argv[1] if len(sys.argv) > 1 else None) as t, cf.ThreadPoolExecutor(4) as ex:
        res = list(ex.map(lambda k: run(k, Path(t), path, lean, leanc), range(len(MUTANTS))))
    for name, ok, got in res:
        print("ok  " if ok else "FAIL", f"{name}: {got}")
    if not all(ok for _, ok, _ in res):
        sys.exit("some mutants survived or a control failed")
    print(f"2 controls passed, {len(res) - 2} mutants rejected")


if __name__ == "__main__":
    main()
