"""Claude: controls for the direct, middle, insert, bridge and overlap box tests. At sample boxes in the middle of
modes, the test passes as written; with the escape threshold raised to 1.01 (G >= 1.01 claimed) and with the strict
lower-bound tests strengthened to |S| * LHI < 1, LHI in 1.05 .. 2, the first LHI that fails is recorded (the tight
intervals, |S| = 1, are proved by exact identities with their own controls in the *_sym.json files); both must fail (a passing check proves nothing until a wrong claim fails)."""
import json
import sys
from mpmath import mpf

import direct_sweep as DS, mid4_sweep as MS, ins_sweep as IS, bridge_sweep as BS, ov_sweep as OS
import direct_escape as DE, direct_lower as DL, mid4_escape as ME, mid4_lower as ML
import ins_escape as IE, ins_lower as IL, bridge_escape as BE, bridge_lower as BL, ov_escape as OE, ov_lower as OL

W = mpf("1e-6")
CASES = [
    ("direct 1", lambda k: DS.box_ok(k, k + W, 1), "0.26", (DE,), (DL,)),
    ("direct 4", lambda k: DS.box_ok(k, k + W, 4), "0.3428", (DE,), (DL,)),
    ("middle 8", lambda k: MS.box_ok(k, k + W, 8), "0.39", (ME,), (ML,)),
    ("insert 15", lambda k: IS.box_ok(k, k + W, 15), "0.48", (IE,), (IL,)),
    ("bridge 19", lambda k: BS.box_ok(k, k + W / 10), "0.5105", (BE,), (BL,)),
    ("overlap 101", lambda k: OS.box_ok(k, k + W / 10, 101), "0.356", (OE,), (OL,)),
    ("overlap 201", lambda k: OS.box_ok(k, k + W / 10, 201), "0.378", (OE,), (OL,)),
]


def run():
    out, allok = {}, True
    for name, f, k, esc, low in CASES:
        k = mpf(k)
        base = f(k)
        for m in esc:
            m.THRESH = mpf("1.01")
        e = f(k)
        for m in esc:
            m.THRESH = 1
        l, lhi = "ok", None
        for v in ("1.05", "1.1", "1.2", "1.5", "2"):
            for m in low:
                m.LHI = mpf(v)
            l = f(k)
            if l != "ok":
                lhi = v
                break
        for m in low:
            m.LHI = 1
        ok = base == "ok" and e != "ok" and l != "ok"
        allok &= ok
        out[name] = [str(base), str(e)[:60], lhi, str(l)[:60], ok]
        print(name, "| as written:", base, "| THRESH 1.01:", str(e)[:40], "| first failing LHI:", lhi, str(l)[:40], "|", ok, flush=True)
    out["ALL"] = allok
    json.dump(out, open("controls_all.json", "w"), indent=1)
    print("ALL", allok)
    if not allok:
        raise SystemExit(1)


if __name__ == "__main__":
    run()
