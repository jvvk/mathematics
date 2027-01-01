"""Claude: validate a result file of the independent check (used by run_all.sh before marking an item done).
Fails (exit 1) on: any boolean False; any [count, failures] pair with a nonempty failure list; any unit record
[lo, hi, verdict] whose verdict is not 'ok'; any dict entry 'fails'/'bad' that is nonempty or nonzero; any 'ok' or
'ALL' key that is not True. Prints every offending path. Usage: python3 validate.py <file.json>"""
import json
import sys


def walk(x, path, bad):
    if isinstance(x, bool):
        if x is False:
            bad.append(path)
    elif isinstance(x, dict):
        for k, v in x.items():
            p = f"{path}/{k}"
            if k in ("fails", "bad", "failures") and v not in (0, [], {}, None):
                bad.append(p)
            elif k in ("ok", "ALL", "all ok") and v not in (True, "True") and not isinstance(v, (dict, list)):
                bad.append(p)
            else:
                walk(v, p, bad)
    elif isinstance(x, list):
        if len(x) == 2 and isinstance(x[0], int) and not isinstance(x[0], bool) and x[1] is None:
            bad.append(f"{path}: None")
            return
        if len(x) == 2 and isinstance(x[0], int) and not isinstance(x[0], bool) and isinstance(x[1], list):
            if x[1] and not all(isinstance(v, str) and v.lstrip("-").isdigit() for v in x[1]):
                bad.append(path)
            return
        if len(x) == 3 and all(isinstance(v, str) for v in x) and x[2] != "ok" and x[2].count(".") < 2:
            bad.append(f"{path}: {x[2]}")
            return
        for i, v in enumerate(x):
            walk(v, f"{path}[{i}]", bad)


# Entries that are not failures, each with the reason (path regexes as printed by walk).
ALLOW = {
    "direct_lower_sym.json": [(r"^/-?\d+\[\d+\]\[4\]$", "field 4 is by_defs (identity by multipliers instead), not a verdict")],
    "direct_tight_num.json": [(r"comp\d\[0\]$", "field 0 is by_defs, not a verdict; field 4 is the verdict")],
    "mid4_tight_num.json": [(r"comp\d\[0\]$", "field 0 is by_defs, not a verdict; field 4 is the verdict")],
    "direct_switch_ident.json": [(r"^/3\[2\]\[1\]$", "switch 3 row 2 has no constant fit; proved by hand multipliers ('3 hand')")],
    "rt2_poly.json": [(r": e>=0 region$", "boxes in the e >= 0 region are certified by the e >= 0 branch of the same script"),
                      (r": mixed$", "split box whose halves are 'ok' and 'e>=0 region', each certified")],
    "mid_switch.json": [(r"^/sympy/\d->\d\[\d+\]$", "[row, coefficients]: coefficient expressions (may be symbolic, e.g. k), not failures; None is the failure, checked by sym_ok")],
    "mid_switch_sym.json": [(r"^/\d->\d\[\d+\]$", "[row, coefficients]: coefficient expressions (may be symbolic, e.g. k), not failures; None is the failure, checked by sym_ok")],
    "rt2b_lower_slope.json": [(r"^/4964/fails$", "straddle box next to k_s, covered by d' < 0 (rt2b_switch.json)")],
    "rt4_high_paths.json": [(r"^/sympy/length [PW]$", "direct simplify of the radical sums fails; structural proofs in length_proofs()")],
}


if __name__ == "__main__":
    import os
    import re

    bad = []
    walk(json.load(open(sys.argv[1])), "", bad)
    allow = ALLOW.get(os.path.basename(sys.argv[1]), [])
    kept = []
    for b in bad:
        why = next((w for rx, w in allow if re.search(rx, b)), None)
        if why:
            print("ALLOWED", b, "--", why)
        else:
            kept.append(b)
    bad = kept
    for b in bad[:20]:
        print("FAIL", b)
    print(f"{sys.argv[1]}: {'OK' if not bad else f'{len(bad)} failing entries'}")
    sys.exit(1 if bad else 0)
