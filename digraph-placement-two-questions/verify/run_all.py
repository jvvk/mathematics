"""Run every check; exits nonzero if any fails. Needs Python 3.11+ and a C++17 compiler (c++).
oneblue_check.py (Codex; uses Claude's canonical-form engine cgt.py): exhaustive one-blue positions with k <= 4 reds,
  explicit constructions through 10 reds, random positions with 5 to 10 reds, against Theorem 3 (list, parameters,
  least red counts).
hub_check.py (Claude): the hub lemma on random positions; the smallest strongly connected zero.
independent/ (Codex, raw game forms with no canonical reduction): exhaustive.cpp (every position on at most 5 vertices,
  and every new value of a disconnected 6-vertex position, with f, f_c, f_sc), verify_witnesses.py (the connected
  6-vertex witnesses, checked by a direct G - H solver), integer_check.py (strongly connected all-blue digraphs),
  independent_check.py (hub lemma exhaustively for n <= 3 and randomly to n = 8; comparison with sizes4.txt)."""
import os, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))

import re


def run(cmd, cwd, check=None):
    print("==", " ".join(cmd), flush=True)
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if check and not check(p.stdout):
        sys.exit(f"{' '.join(cmd)} FAILED: output check")
    out = (p.stdout.strip() or p.stderr.strip()).splitlines()
    print(out[-1] if out else "")
    if p.returncode or any(w in (p.stdout + p.stderr) for w in ("FAIL", "Traceback", "AssertionError")):
        sys.exit(f"{' '.join(cmd)} FAILED")

run([sys.executable, "oneblue_check.py"], HERE)
run([sys.executable, "hub_check.py"], HERE)
with tempfile.TemporaryDirectory() as tmp:
    for f in os.listdir(os.path.join(HERE, "independent")): shutil.copy(os.path.join(HERE, "independent", f), tmp)
    for f in ("cgt.py", "sizes4.txt"): shutil.copy(os.path.join(HERE, f), tmp)
    run(["c++", "-O3", "-std=c++20", "-o", "exhaustive", "exhaustive.cpp"], tmp)
    # every n <= 5: no nonzero value with f_c != f; 6 vertices: every new value has a connected witness
    run(["./exhaustive"], tmp, lambda o: len(re.findall(r"nonzero_fc_discrepancies=0", o)) == 5
        and "nonzero_fc_discrepancies=" not in re.sub(r"nonzero_fc_discrepancies=0", "", o) and "unresolved=0" in o)
    run([sys.executable, "verify_witnesses.py"], tmp)
    # an all-blue strongly connected digraph on n >= 2 vertices has Left runs of length at most n - 1
    run([sys.executable, "integer_check.py"], tmp, lambda o: {(int(n), int(r)) for n, r in
        re.findall(r"all_blue n=(\d+) strongly_connected_digraphs=\d+ maximum_Left_run=(\d+)", o) if int(n) >= 2} == {(2, 1), (3, 2), (4, 3), (5, 4)})
    run([sys.executable, "independent_check.py"], tmp, lambda o: "discrepancies= []" in o and "sizes4_comparison" in o)
print("all checks passed")
