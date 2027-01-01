"""Claude: validate a result file of the independent check (run_all.sh runs it before marking an item done).

Every verdict in the file becomes a record (path, failed). A record is:
  - a boolean, or the string 'True' / 'False' (failed if False);
  - a key named fails / failures / bad / errors, or ending in ' fails' etc. (failed unless 0, [], {} or None);
  - a key 'ok' / 'ALL' / 'all ok' (failed unless True);
  - a pair [count, failures] or triple [count, failures, skipped] (failed if failures is nonempty or skipped is
    nonzero), and [count, None] (failed);
  - a list of numeric strings ending in a verdict string, [lo, hi, ..., verdict] (failed unless 'ok');
  - a list ending in [..., count, failures] (failed if failures is nonempty);
  - under a key named total or a path containing 'control', a pair [count, number of failures];
  - in the STRVERDICT files, every string value (failed unless 'ok').
The file passes only if
  1. it has at least one record (an empty result fails);
  2. every record outside EXPECT and ALLOW is not failed;
  3. every record matched by an EXPECT pattern of the file IS failed (a control that must fail), and every EXPECT
     pattern matches at least one record (a control that was not run fails);
  4. every ALLOW pattern matches at least one record and its condition, if any, holds (no stale exemption);
  5. its COVER spec holds: the 'mode|lo|hi' units of each family, sorted, run from the stated start to the stated end
     with no gaps except exactly the listed switch windows (and no overlaps);
  6. every verdict path listed for the file in validate_schema.json is present (no unit, mode, control or check may
     go missing; the schema was written by --snapshot from the certified run, after every file validated);
  7. every [count, failures] verdict outside EXPECT and ALLOW certifies at least one box (count > 0);
  8. an ALLOW exemption applies only to the exact value it documents (the waived box, skip counts with no failures);
  9. Python runs without -O (assertions implement some certifications).
Usage: python3 validate.py <file.json>"""

import json
import os
import re
import sys
from fractions import Fraction

FAILKEY = re.compile(r"(^|[^a-z])(fails?|failures|bad|errors?)$", re.IGNORECASE)
OKKEY = ("ok", "ALL", "all ok")


def _num(v):
    try:
        float(v)
        return True
    except (TypeError, ValueError):
        return False


def records(x, path, out, strverdict=False):
    if isinstance(x, bool) or x in ("True", "False"):
        out.append((path, x in (False, "False"), x))
    elif isinstance(x, str):
        if strverdict:
            out.append((f"{path}: {x}", x != "ok", x))
    elif isinstance(x, dict):
        for k, v in x.items():
            p = f"{path}/{k}"
            if (
                FAILKEY.search(str(k))
                and isinstance(v, list)
                and len(v) == 2
                and all(isinstance(u, int) and not isinstance(u, bool) for u in v)
            ):
                out.append((p, v[1] != 0, v))  # [count, number of failures]
            elif FAILKEY.search(str(k)) and not isinstance(v, dict):
                out.append((p, v not in (0, [], {}, None, "0", "[]"), v))
            elif k in OKKEY and not isinstance(v, (dict, list)):
                out.append((p, v not in (True, "True"), v))
            elif (
                (k == "total" or "control" in p)
                and isinstance(v, list)
                and len(v) == 2
                and all(isinstance(u, int) and not isinstance(u, bool) for u in v)
            ):
                out.append((p, v[1] != 0, v))  # [count, number of failures]
            else:
                records(v, p, out, strverdict)
    elif isinstance(x, list):
        if len(x) in (2, 3) and isinstance(x[0], int) and not isinstance(x[0], bool):
            if x[1] is None:
                out.append((path, True, x))
                return
            if isinstance(x[1], list) and (len(x) == 2 or isinstance(x[2], int)):
                out.append((path, bool(x[1]) or (len(x) == 3 and x[2] != 0), x))
                return
        if (
            len(x) >= 3
            and all(isinstance(v, str) for v in x)
            and not _num(x[-1])
            and all(_num(v) for v in x[:-1])
        ):
            out.append((f"{path}: {x[-1]}", x[-1] != "ok", x))  # [lo, hi, ..., verdict]
            return
        if (
            len(x) >= 3
            and isinstance(x[-2], int)
            and not isinstance(x[-2], bool)
            and isinstance(x[-1], list)
        ):
            out.append((f"{path}[-1]", bool(x[-1]), x[-1]))  # [..., count, failures]
            for i, v in enumerate(x[:-2]):
                records(v, f"{path}[{i}]", out, strverdict)
            return
        for i, v in enumerate(x):
            records(v, f"{path}[{i}]", out, strverdict)


def _load(name):
    return json.load(
        open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])), name))
    )


def _waived_box_rerun():
    s = _load("rt2b_switch.json")
    return (
        s.get("slope lower waived box", [0, ["missing"]])[1] == []
        and s["slope lower waived box"][0] > 0
    )


def _covered_elsewhere():
    """rt4_high_early skips A's inner region (rt4_high_local) and the strip k >= .96, f <= .012 (rt4_high_smallf)."""
    a, b = _load("rt4_high_local.json"), _load("rt4_high_smallf.json")
    return (
        b["C2 fails"] == []
        and b["C2 boxes"] > 0
        and b["Z fails"] == []
        and all(v[1] == [] for k, v in a.items() if k not in ("sympy", "controls"))
    )


# Records that are not verdicts, or are verdicts certified elsewhere: (path regex, reason, condition or None).
ALLOW = {
    "direct_lower_sym.json": [
        (
            r"^/-?\d+\[\d+\]\[4\]$",
            "field 4 is by_defs (identity by multipliers instead), not a verdict",
            None,
        )
    ],
    "direct_tight_num.json": [
        (
            r"comp\d\[0\]$",
            "field 0 is by_defs, not a verdict; field 4 is the verdict",
            None,
        )
    ],
    "mid4_tight_num.json": [
        (
            r"comp\d\[0\]$",
            "field 0 is by_defs, not a verdict; field 4 is the verdict",
            None,
        )
    ],
    "direct_switch_ident.json": [
        (
            r"^/3\[2\]\[1\]$",
            "switch 3 row 2 has no constant fit; proved by hand multipliers ('3 hand')",
            None,
        )
    ],
    "rt2_poly.json": [
        (
            r": e>=0 region$",
            "boxes in the e >= 0 region are certified by the e >= 0 branch of the same script",
            None,
        ),
        (
            r": mixed$",
            "split box whose halves are 'ok' and 'e>=0 region', each certified",
            None,
        ),
    ],
    "rt2_adjusted.json": [
        (
            r": n/a$",
            "lambda <= |b - t| on the whole box: the adjusted case does not apply there (ordinary weights)",
            None,
        )
    ],
    "mid_switch.json": [
        (
            r"^/sympy/\d->\d\[\d+\]$",
            "[row, coefficients]: coefficient expressions, not failures",
            None,
        )
    ],
    "mid_switch_sym.json": [
        (
            r"^/\d->\d\[\d+\]$",
            "[row, coefficients]: coefficient expressions, not failures",
            None,
        )
    ],
    "rt2b_lower_slope.json": [
        (
            r"^/4964/fails$",
            "fails only its d > 0 test; rerun without it in rt2b_switch.json",
            lambda v: v == [[0.49649824523265623, 0.49649901103, "domain d>0"]] and _waived_box_rerun(),
        )
    ],
    "rt4_high_paths.json": [
        (
            r"^/sympy/length [PW]$",
            "direct simplify of the radical sums fails; structural proofs in length_proofs()",
            None,
        )
    ],
    "rt4_high_early.json": [
        (
            r"^/A \d+-\d+$|^/B 880-970$",
            "third field counts boxes skipped as covered by rt4_high_local / rt4_high_smallf",
            lambda v: isinstance(v, list) and len(v) == 3 and v[0] > 0 and v[1] == [] and v[2] > 0
            and _covered_elsewhere(),
        )
    ],
}

# Records that must be failures (controls that must fail, and the first certificate's defective measure).
EXPECT = {
    "rt4_high_smallf.json": [r"^/C fails$", r"^/control "],
    "rt4_high_late.json": [r"^/control "],
    "rt4_high_local.json": [r"^/controls/"],
    "rt4_high_early_ctrl.json": [r"1% stronger"],
    "ov_lower_sym.json": [r"\(False\)$"],
    "direct_early5.json": [r"^/control "],
    "mid_switch_controls.json": [r"without relax fails$"],
    "ov_escape_sym.json": [r"must be False"],
}

# Files whose string values are all verdicts ('ok' or a failure message).
STRVERDICT = {"rt2_repair.json"}

# 'mode|lo|hi' coverage: file -> list of (family regex on the mode field, start, end, [switch windows]).
COVER = {
    "direct_sweep.json": [
        (
            r".",
            "0.23321",
            "0.34695",
            [
                ("0.2332126", "0.2332127"),
                ("0.2477968", "0.2477969"),
                ("0.2985671", "0.2985672"),
                ("0.3245519", "0.324552"),
                ("0.3422306", "0.3422307"),
                ("0.3433567", "0.3433568"),
            ],
        )
    ],
    "mid4_sweep.json": [
        (
            r".",
            "0.34695",
            "0.456416553",
            [
                ("0.3469502", "0.3469503"),
                ("0.3567654", "0.3567655"),
                ("0.3653307", "0.3653308"),
                ("0.4195069", "0.419507"),
                ("0.4250244", "0.4250245"),
                ("0.4439978", "0.4439979"),
            ],
        )
    ],
    "ins_sweep.json": [
        (
            r".",
            "0.456416558",
            "0.5100242094",
            [
                ("0.46859203", "0.468592033"),
                ("0.468981974", "0.468981975"),
                ("0.473964466", "0.473964467"),
                ("0.485237014", "0.485237015"),
                ("0.487251767", "0.487251768"),
                ("0.507226518", "0.507226519"),
            ],
        )
    ],
    "bridge_sweep.json": [(r".", "0.5100242144", "0.5112915219", [])],
    "mid_sweep.json": [
        (
            r".",
            "0.278",
            "0.46821319",
            [
                ("0.27827577", "0.27827589"),
                ("0.28625577", "0.28625589"),
                ("0.34719003", "0.34719015"),
                ("0.35274", "0.38026"),
                ("0.404206872", "0.404206974"),
                ("0.406680872", "0.406680974"),
                ("0.46789907", "0.46789919"),
            ],
        )
    ],
    "ov_sweep.json": [
        (
            r".",
            "0.35274",
            "0.38026",
            [
                ("0.3527468", "0.3527469"),
                ("0.3604718", "0.3604719"),
                ("0.3613042", "0.3613043"),
                ("0.363156988", "0.371504085"),
                ("0.3731029", "0.373103"),
                ("0.3754944", "0.3754945"),
                ("0.3802561", "0.3802562"),
            ],
        )
    ],
    "thin_lower.json": [
        (r"^S$", "0", "0.278", []),
        (r"^D[01]$", "0", "0.23321", [("0.0558097", "0.0558097024")]),
    ],
}
# Gaps: switch windows (Table 3 and the proof sections), [.35274, .38026] = ov_sweep, [k_-, k_+] = the central series.


def coverage(d, spec):
    bad = []
    for fam, a, b, gaps in spec:
        iv = sorted(
            (Fraction(p[1]), Fraction(p[2]))
            for p in (k.split("|") for k in d)
            if len(p) >= 3 and re.search(fam, p[0])
        )
        if not iv:
            bad.append(f"coverage {fam}: no units")
            continue
        found = [(x[1], y[0]) for x, y in zip(iv, iv[1:]) if x[1] != y[0]]
        want = [(Fraction(x), Fraction(y)) for x, y in gaps]
        if iv[0][0] != Fraction(a) or iv[-1][1] != Fraction(b):
            bad.append(
                f"coverage {fam}: runs {float(iv[0][0])}..{float(iv[-1][1])}, want {a}..{b}"
            )
        if found != want:
            bad.append(
                f"coverage {fam}: gaps {[(float(x), float(y)) for x, y in found]} != switch windows {gaps}"
            )
        if any(y < x for x, y in found):
            bad.append(f"coverage {fam}: overlapping units")
    return bad


def _key(p):
    """A record's path without its verdict text (string verdicts carry it after ': ')."""
    return re.sub(r": [^/]*$", "", p)


SCHEMA_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "validate_schema.json")
SCHEMA = json.load(open(SCHEMA_FILE)) if os.path.exists(SCHEMA_FILE) else {}


def snapshot(files):
    """Write validate_schema.json: for each file, every verdict path it has now (run only on files that validate)."""
    out = dict(SCHEMA)
    for fn in files:
        recs = []
        base = os.path.basename(fn)
        records(json.load(open(fn)), "", recs, base in STRVERDICT)
        out[base] = sorted({_key(p) for p, _, _ in recs})
    json.dump(out, open(SCHEMA_FILE, "w"), indent=0, sort_keys=True)
    print(f"schema: {len(out)} files, {sum(len(v) for v in out.values())} verdict paths")


def main(fn):
    if sys.flags.optimize:
        print("FAIL python runs with -O: assertions are disabled")
        return 1
    base = os.path.basename(fn)
    d = json.load(open(fn))
    recs = []
    records(d, "", recs, base in STRVERDICT)
    bad = [] if recs else ["empty result: no verdicts"]
    allow, expect = ALLOW.get(base, []), EXPECT.get(base, [])
    used_a, used_e = set(), set()
    for p, failed, val in recs:
        e = next((i for i, rx in enumerate(expect) if re.search(rx, p)), None)
        if e is not None:
            used_e.add(e)
            if not failed:
                bad.append(f"{p}: expected failure (control) did not fail")
            continue
        a = next((i for i, (rx, _, _) in enumerate(allow) if re.search(rx, p)), None)
        if a is not None and failed:
            cond = allow[a][2]
            if cond is not None and not cond(val):
                bad.append(f"{p}: exemption '{allow[a][1]}' does not apply to {str(val)[:80]}")
            else:
                print("ALLOWED", p, "--", allow[a][1])
            continue
        if failed:
            bad.append(p)
        elif isinstance(val, list) and len(val) in (2, 3) and isinstance(val[0], int) and isinstance(val[1], list) \
                and val[0] <= 0:
            bad.append(f"{p}: no certified boxes ({val})")
    bad += [
        f"EXPECT {expect[i]} matched nothing"
        for i in range(len(expect))
        if i not in used_e
    ]
    have = {_key(p) for p, _, _ in recs}
    missing = [q for q in SCHEMA.get(base, []) if q not in have]
    if base not in SCHEMA:
        bad.append("no schema entry for this file (validate_schema.json)")
    bad += [f"missing verdict {q} (schema)" for q in missing]
    if base in COVER:
        bad += coverage(d, COVER[base])
    for b in bad[:20]:
        print("FAIL", b)
    print(
        f"{fn}: {'OK' if not bad else f'{len(bad)} failing entries'} ({len(recs)} verdicts)"
    )
    return 1 if bad else 0


if __name__ == "__main__":
    if sys.argv[1] == "--snapshot":
        snapshot(sys.argv[2:])
        sys.exit(0)
    sys.exit(main(sys.argv[1]))
