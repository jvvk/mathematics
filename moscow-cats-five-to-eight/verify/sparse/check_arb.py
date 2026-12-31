"""Arb check of the 110 saved weight certificates for the remark after Theorem 2 (Codex's verifier, reused).

Each record of weightsall.jsonl is (row, kind, data); row indexes allrank (1-based). verifyweights.check(p, 9, ...)
asserts the second bound of Lemma 10 exceeds the first at k = 9 with D from the gcd >= 9 rule, which excludes P for
every k >= 9. Usage, from this folder: python3 check_arb.py
"""
import json
import sys
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assert statements")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "degree14"))
import verifyweights  # noqa: E402

rows = [json.loads(l[l.index('['):]) for l in open('allrank')]
records = [json.loads(l) for l in open('weightsall.jsonl')]
assert len(rows) == 113 and len(records) == 110 and len({r[0] for r in records}) == 110
for i, kind, data in records:
    verifyweights.check(rows[i - 1], 9, kind, data)
print(f"Arb: {len(records)} of {len(rows)} excluded for every k >= 9; unresolved "
      f"{sorted(set(range(1, 114)) - {r[0] for r in records})}")
