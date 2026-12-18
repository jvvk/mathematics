"""Negative controls for recheck_independent.py: each corrupted certificate must be rejected (Reject raised).
A crash of any other kind counts as a failure of the control, not a rejection."""
import copy, pickle, sys
from fractions import Fraction
sys.path.insert(0, __import__('os').path.dirname(__file__))
from recheck_independent import check_certificate, Reject

CERTS = sys.argv[1]
GOOD = ["cert_9_5_1", "cert_11_6_2", "cert_13_7_3", "cert_16_11_0"]

def leaves(tree, kind):
    return [i for i, e in enumerate(tree) if e[0] == kind]

def subtree_end(tree, i):
    need = 1
    while need:
        need += 2 if tree[i][0] == "B" else 0
        need -= 1
        i += 1
    return i

def mutants(c):
    t = c["tree"]
    L = leaves(t, "L")
    if L:
        i = L[0]; y, mu = t[i][1]
        S = next(iter(y))
        m = copy.deepcopy(c); y2 = dict(y); y2[S] = Fraction(y[S]) / 2; m["tree"][i] = ("L", (y2, mu)); yield "halve one dual weight", m
        m = copy.deepcopy(c); y2 = {s: Fraction(v) * 2 for s, v in y.items()}; m["tree"][i] = ("L", (y2, mu)); yield "double the dual", m
        m = copy.deepcopy(c); mu2 = list(mu); mu2[0] = Fraction(-1, 10**6); m["tree"][i] = ("L", (y, mu2)); yield "negative mu", m
    if t[0][0] == "B":
        e = subtree_end(t, 1)
        m = copy.deepcopy(c); m["tree"] = [t[0], ("C",)] + t[e:]; yield "replace include subtree by C", m
        m = copy.deepcopy(c); m["tree"] = t[:e] + [("C",)]; yield "replace exclude subtree by C", m
    m = copy.deepcopy(c); m["tree"] = t[:-1]; yield "truncate", m
    m = copy.deepcopy(c); m["tree"] = t + [("C",)]; yield "extra entry", m
    m = copy.deepcopy(c); m["N"] = c["N"] - 1; yield "N lowered by one", m
    m = copy.deepcopy(c); m["H"] = Fraction(c["H"]) + Fraction(1, 100); yield "H raised by 1/100", m

bad = 0
for name in GOOD:
    c = pickle.load(open(f"{CERTS}/{name}.pkl", "rb"))
    check_certificate(c)
    print(name, "good certificate accepted")
    for label, m in mutants(c):
        try:
            check_certificate(m); print(name, label, "ACCEPTED (control failed)"); bad += 1
        except Reject as e:
            print(name, label, "rejected:", e)
print("CONTROLS PASS" if bad == 0 else f"CONTROLS FAIL ({bad})")
sys.exit(1 if bad else 0)
