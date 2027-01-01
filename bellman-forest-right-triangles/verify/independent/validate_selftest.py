"""Claude: planted bad results that validate.py must reject (python3 validate_selftest.py; exit 0 = all rejected).
Each case is one mutated result file in its own temporary folder, beside copies of the files its exemptions read."""

import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DEPS = ("rt4_high_local.json", "rt4_high_smallf.json", "rt2b_switch.json")


def load(name):
    return json.load(open(os.path.join(HERE, name)))


def case(label, name, data):
    return label, name, data


def drop(d, key):
    d = dict(d)
    del d[key]
    return d


def setkey(d, key, v):
    d = json.loads(json.dumps(d))
    d[key] = v
    return d


smallf, sweep, slope = (
    load("rt4_high_smallf.json"),
    load("direct_sweep.json"),
    load("rt2b_lower_slope.json"),
)
early, bridge = load("rt4_high_early.json"), load("bridge_upper_sweep.json")
ctl = load("mid_switch_controls.json")
extra_fail = json.loads(json.dumps(slope))
extra_fail["4964"]["fails"].append([0.4964, 0.49641, "escape"])
CASES = [
    case("empty result", "x.json", {}),
    case("nonempty 'C2 fails'", "x.json", {"C2 fails": [[0.66, 0, "x"]], "ok": True}),
    case("[count, [], skipped] with a skip", "x.json", {"A 1-2": [5, [], 1]}),
    case("total with failures", "x.json", {"total": [10, 2]}),
    case("string verdict not ok", "x.json", {"a": ["0.1", "0.2", "escape fail"]}),
    case("[count, None]", "x.json", {"a": [3, None]}),
    case(
        "control that did not fail",
        "rt4_high_smallf.json",
        setkey(smallf, "control Z M^2 x .999 fails", False),
    ),
    case("coverage gap in a sweep", "direct_sweep.json", drop(sweep, sorted(sweep)[5])),
    case(
        "controls not run",
        "mid_switch_controls.json",
        {k: v for k, v in ctl.items() if "relax" not in k},
    ),
    # bypasses reported by the Codex fix check of 1 January 2027
    case("extra failure under the waived box", "rt2b_lower_slope.json", extra_fail),
    case(
        "failure list under an exempted skip record",
        "rt4_high_early.json",
        setkey(early, "A 661-710", [101, [["k", "f", "g", "fail"]], 0]),
    ),
    case(
        "Z control removed",
        "rt4_high_smallf.json",
        drop(smallf, "control Z M^2 x .999 fails"),
    ),
    case(
        "sweep unit replaced by null",
        "direct_sweep.json",
        setkey(sweep, sorted(sweep)[3], None),
    ),
    case("bridge mode 21 deleted", "bridge_upper_sweep.json", drop(bridge, "21")),
    case("rt1_rigorous replaced by {ok: true}", "rt1_rigorous.json", {"ok": True}),
    case(
        "zero certified boxes",
        "rt4_high_early.json",
        setkey(early, "E 661-710", [0, [], 0]),
    ),
]

bad = []
for label, name, data in CASES:
    T = tempfile.mkdtemp()
    for f in DEPS:
        shutil.copy(os.path.join(HERE, f), T)
    json.dump(data, open(os.path.join(T, name), "w"))
    r = subprocess.run(
        [sys.executable, os.path.join(HERE, "validate.py"), os.path.join(T, name)],
        capture_output=True,
        text=True,
    )
    first = next(
        (l for l in r.stdout.splitlines() if l.startswith("FAIL")),
        r.stdout.strip()[-80:],
    )
    print(f"{'rejected' if r.returncode == 1 else 'ACCEPTED'}  {label}: {first[:100]}")
    if r.returncode != 1:
        bad.append(label)
    shutil.rmtree(T)
r = subprocess.run(
    [
        sys.executable,
        "-O",
        os.path.join(HERE, "validate.py"),
        os.path.join(HERE, "rt1_rigorous.json"),
    ],
    capture_output=True,
    text=True,
)
print(f"{'rejected' if r.returncode == 1 else 'ACCEPTED'}  python -O")
bad += [] if r.returncode == 1 else ["-O"]
print(f"ALL {len(CASES) + 1} REJECTED" if not bad else f"NOT REJECTED: {bad}")
sys.exit(1 if bad else 0)
