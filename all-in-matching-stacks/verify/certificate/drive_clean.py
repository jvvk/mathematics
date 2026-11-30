"""Clean end-to-end certification of f(x,1,z) - f(1,1,z) > 0 on the open rectangle 0 < x < 1, Z0 < z < Z1.
Evaluation: fastcert (exact C++ port of cert.check; cross-checked). Splitting: cert.split (exact). Faces fastcert refuses
(size guard) go to cert.check in Python. Every certified face is logged to <run>/faces.txt.gz
(dim; vertices; N; margin) for independent re-verification. Resumable: state in <run>/state.json.
Usage: python3 drive_clean.py <run> [Z0 Z1]      default Z0 = 2^-14, Z1 = 32.
Exit status: 0 certified (0 failed cells); 4 some cell failed (also with STOP_ON_FAIL / MAX_SPLITS); 2 the evaluator
died or exited nonzero. Checking mode (set by check_certificate.py): STOP_ON_FAIL=1 exits 4 at the first failed face, and MAX_SPLITS=<n> exits 4
once more than n splits are needed, so a wrong evaluator is rejected at once instead of splitting without end."""
import gzip, json, os, subprocess, sys, time
from fractions import Fraction as F
from cert import split, check

DEPTHS = (8, 10, 12, 13)
THETA = F(1, 6 ** 6)


def enc(face): return [face[0], [[str(a), str(b)] for a, b in face[1]]]
def dec(e): return (e[0], [(F(a), F(b)) for a, b in e[1]])


run = sys.argv[1]; os.makedirs(run, exist_ok=True); st = os.path.join(run, "state.json")
if os.path.exists(st): S = json.load(open(st))
else:
    Z0 = F(sys.argv[2]) if len(sys.argv) > 2 else F(1, 2 ** 14); Z1 = F(sys.argv[3]) if len(sys.argv) > 3 else F(32)
    S = {"rect": [str(Z0), str(Z1)], "pending": [enc((2, [(F(0), Z0), (F(1), Z0), (F(1), Z1), (F(0), Z1)]))],
         "ok": 0, "splits": 0, "fails": [], "minm": None, "depths": {}, "python": 0}
log = gzip.open(os.path.join(run, "faces.txt.gz"), "at")
proc = subprocess.Popen(["nice", "-n", "19", os.environ.get("FASTCERT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "fastcert"))], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
CH = 2000; t0 = time.time()
DEEP_DIAM = F(1, 2 ** 8)  # faces wider than this use the shallow rule (split early)
STOP_ON_FAIL = os.environ.get("STOP_ON_FAIL") == "1"
MAX_SPLITS = int(os.environ["MAX_SPLITS"]) if "MAX_SPLITS" in os.environ else None


def abort(why):
    proc.kill(); print(f"ABORT {why}", flush=True); sys.exit(4)


def record(e, N, m):
    S["ok"] += 1; S["depths"][str(N)] = S["depths"].get(str(N), 0) + 1
    if S["minm"] is None or m < F(S["minm"]): S["minm"] = str(m)
    log.write(f"{e[0]};{' '.join(a + ',' + b for a, b in e[1])};{N};{m}\n")

while S["pending"]:
    batch = S["pending"][:CH]; S["pending"] = S["pending"][CH:]
    for n, e in enumerate(batch):
        vs = dec(e)[1]
        diam = max(max(v[0] for v in vs) - min(v[0] for v in vs), max(v[1] for v in vs) - min(v[1] for v in vs))
        mode = 1 if diam <= DEEP_DIAM else 0
        proc.stdin.write(f"{n} {len(vs)} {mode} " + " ".join(f"{x.numerator} {x.denominator} {z.numerator} {z.denominator}" for x, z in vs) + "\n")
    proc.stdin.flush()
    for n, e in enumerate(batch):
        p = proc.stdout.readline().split()
        if len(p) < 2: print(f"EVALUATOR DIED (exit {proc.poll()})", flush=True); sys.exit(2)
        status = p[1]
        if status not in ("ok", "split", "big", "fail") or (status == "fail" and len(p) != 4):
            print(f"EVALUATOR BAD OUTPUT {p}", flush=True); sys.exit(2)
        if status == "ok": record(e, int(p[2]), F(int(p[3]), 3 * 6 ** int(p[2])))
        elif status == "split":
            S["splits"] += 1; S["pending"].extend(enc(f) for f in split(dec(e), tuple(int(t) for t in p[4:7])))
        elif status == "big":  # Python fallback, same algorithm as drive.work (deep-first)
            S["python"] += 1; face = dec(e); last = None
            for N in DEPTHS:
                m, und = check(face, N, THETA)
                if m > 0: record(e, N, m); break
                last = (N, m, und)
            else:
                N, m, und = last
                if und:
                    L = max(und.items(), key=lambda kv: kv[1])[0]
                    S["splits"] += 1; S["pending"].extend(enc(f) for f in split(face, L))
                else: S["fails"].append([e, N, str(m)])
        else: S["fails"].append([e, int(p[2]), str(F(int(p[3]), 3 * 6 ** int(p[2])))])
        if STOP_ON_FAIL and S["fails"]: abort(f"face failed: {S['fails'][0]}")
        if MAX_SPLITS is not None and S["splits"] > MAX_SPLITS: abort(f"more than {MAX_SPLITS} splits")
    log.flush(); json.dump(S, open(st + ".tmp", "w")); os.replace(st + ".tmp", st)
    print(f"[{time.time()-t0:6.0f}s] pending {len(S['pending'])} ok {S['ok']} splits {S['splits']} python {S['python']} fails {len(S['fails'])} minm {float(F(S['minm'])) if S['minm'] else None}", flush=True)
proc.stdin.close(); rc = proc.wait(); log.close()
print("DONE", json.dumps({k: S[k] for k in ("rect", "ok", "splits", "python", "minm", "depths")}), "fails", len(S["fails"]))
if rc != 0: print(f"EVALUATOR EXIT {rc}", flush=True); sys.exit(2)
sys.exit(4 if S["fails"] else 0)
