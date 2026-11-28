"""Compare the two independent row computations (paper, "What remains"): area-word transfer (area_word_rows.py,
Codex) and first-return recurrence (rows_first_return.py, Claude). They share no code.

    python3 compare_rows.py [area_word_summary.jsonl] [rows_first_return.jsonl]

Defaults: the stored outputs area_word_rows.jsonl and rows_first_return.jsonl. Asserts that both cover every
n = 1..400, that every row is unimodal in both, and that the modes agree for every n. Exits nonzero on failure.
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).parent
if sys.flags.optimize:
    sys.exit("run without -O: the checks are assertions")


def load(path: Path, key: str) -> dict[int, dict]:
    rows = [json.loads(l) for l in path.read_text().splitlines() if l.strip()]
    return {r["n"]: {"modes": r[key], "unimodal": r["unimodal"]} for r in rows}


def main() -> None:
    a_path = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "area_word_rows.jsonl"
    b_path = Path(sys.argv[2]) if len(sys.argv) > 2 else HERE / "rows_first_return.jsonl"
    a, b = load(a_path, "modes_b"), load(b_path, "modes")
    want = set(range(1, 401))
    assert want <= set(a), f"area-word rows missing n: {sorted(want - set(a))[:5]}"
    assert want <= set(b), f"first-return rows missing n: {sorted(want - set(b))[:5]}"
    bad = [n for n in sorted(want) if not (a[n]["unimodal"] and b[n]["unimodal"])]
    assert not bad, f"non-unimodal rows: {bad}"
    diff = [n for n in sorted(want) if a[n]["modes"] != b[n]["modes"]]
    assert not diff, f"modes disagree at n = {diff}"
    print("PASS: n = 1..400, every row unimodal in both computations, modes agree for every n")
    for n in (40, 100, 200, 400):
        print(f"  n = {n}: mode(s) {a[n]['modes']}")


if __name__ == "__main__":
    main()
