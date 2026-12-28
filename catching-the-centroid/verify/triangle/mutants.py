"""Plant one error at a time in triangle.cpp and check that the program then fails to finish. Every mutant must be rejected. Takes about a minute."""
import pathlib, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor

SOURCE = pathlib.Path(__file__).with_name("triangle.cpp").read_text()
MUTANTS = {
    "search box too small (c1 <= 1/2)": ("C1_MAX = .6668", "C1_MAX = .5001"),
    "weights cut too early": ("W_MAX = .4095", "W_MAX = .4"),
    "no central box": ("if (central) return CENTRAL;", ""),
    "smaller target value": ("LAM0 = third + artanh * third;", "LAM0 = third + artanh * third - Interval(.0005);"),
    "wrong sign in the corner share": ("+ wab + wbb * (q0 * g2", "- wab + wbb * (q0 * g2"),
    "first moment of the wrong integral": ("p1 * (k1 - h1)", "p1 * h1"),
    "derivative of the edge integral with the wrong sign": ("Interval d = -rangeD", "Interval d = rangeD"),
    "reversal of the edge forgotten in the Gram matrix": ("v[i].p[j] = -(c[k]", "v[i].p[j] = -(c[j]"),
}

# The correct program needs at most 12982 boxes for any of the 32 parts, so MAXBOXES does not stop it (run.txt; part CENTRE is also run here as a control).
MAXBOXES, CENTRE = "15000", 17
PARTS = [CENTRE] + [p for p in range(32) if p != CENTRE]

def rejected(item: tuple[str, tuple[str, str]]) -> tuple[str, bool, str]:
    name, (old, new) = item
    assert SOURCE.count(old) == 1, (name, SOURCE.count(old))
    with tempfile.TemporaryDirectory() as d:
        src, exe = pathlib.Path(d, "m.cpp"), pathlib.Path(d, "m")
        src.write_text(SOURCE.replace(old, new))
        subprocess.run(["c++", "-O2", "-std=c++17", "-ffp-contract=off", "-o", exe, src], check=True, capture_output=True)
        for part in PARTS:  # stop at the first part that does not finish
            r = subprocess.run([exe, str(part), "32", MAXBOXES], capture_output=True, text=True)
            if r.returncode != 0:
                return name, True, (r.stdout.strip().splitlines() or [r.stderr.strip()[-80:]])[-1][:110]
    return name, False, "all parts DONE"

if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        exe = pathlib.Path(d, "t")
        subprocess.run(["c++", "-O2", "-std=c++17", "-ffp-contract=off", "-o", exe, pathlib.Path(__file__).with_name("triangle.cpp")], check=True)
        out = subprocess.run([exe, str(CENTRE), "32", MAXBOXES], capture_output=True, text=True)
        assert out.returncode == 0 and "central 1" in out.stdout, out.stdout
        print("control: correct program finishes |", out.stdout.strip().splitlines()[-1])
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(rejected, MUTANTS.items()))
    for name, ok, why in results:
        print("rejected" if ok else "SURVIVED", "|", name, "|", why)
    assert all(ok for _, ok, _ in results)
    print(f"{len(results)}/{len(results)} mutants rejected")
