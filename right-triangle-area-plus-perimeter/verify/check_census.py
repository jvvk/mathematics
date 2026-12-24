"""Assert the census.c histogram against Table 1 and the abstract (no value with R >= 4 up to 10^15)."""
import re
import sys

EXPECTED = {5: (605, 41, 2), 7: (10202, 244, 7), 9: (142927, 1030, 19), 11: (1826700, 3487, 50),
            13: (22168363, 10452, 80), 15: (260444246, 28032, 98)}


def main(path: str) -> None:
    text = open(path).read()
    rows = {int(e): tuple(map(int, v.split())) for e, v in re.findall(r"N_k\(1e(\d+)\): (.*)", text)}
    final = dict(re.findall(r"R=(\d+): (\d+)", text))
    rows[15] = (int(final["1"]), int(final["2"]), int(final["3"]), int(final.get("4", 0)), 0)
    assert re.search(r"triangles=260500604\b", text), "total triangle count"
    assert set(final) == {"1", "2", "3"}, f"multiplicities present: {sorted(final)}"
    for e, exp in EXPECTED.items():
        assert rows[e][:3] == exp, (e, rows[e], exp)
        assert rows[e][3:] in ((0, 0), (0,)), (e, rows[e])
        print(f"census 1e{e}: N1, N2, N3 = {exp} OK")
    print("CENSUS CHECK PASSED")


if __name__ == "__main__":
    main(sys.argv[1])
