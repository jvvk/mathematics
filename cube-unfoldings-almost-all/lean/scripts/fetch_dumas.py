#!/usr/bin/env python3
"""Fetch fourteen Lean files by Jonathan Dumas and port them to Lean 4.36.

    python3 scripts/fetch_dumas.py [--from DIR]

The formal proof uses the rounding and concentration results from "Almost all trees are graceful" by Jonathan Dumas,
https://github.com/udoj/almost-all-trees-are-graceful. That repository states no licence, so its files are not
included here. This script downloads them at a fixed commit, checks their SHA-256 hashes, applies the changes listed
in dumas-port.json (import paths and the port to Lean 4.36), and checks the hashes of the results.
--from DIR reads the original files from DIR/Graceful/ (a local clone at that commit) instead of the network.
"""
import hashlib
import json
import sys
import urllib.request
from pathlib import Path

COMMIT = "f802a23ae583261450673d04e3463bec21570b2d"
URL = "https://raw.githubusercontent.com/udoj/almost-all-trees-are-graceful/" + COMMIT + "/"
HERE = Path(__file__).resolve().parent
TARGET = HERE.parent / "LeanProofs" / "CubeTiling" / "Dumas"


def sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def main() -> None:
    local = Path(sys.argv[2]) if sys.argv[1:2] == ["--from"] and len(sys.argv) == 3 else None
    TARGET.mkdir(parents=True, exist_ok=True)
    port = json.loads((HERE / "dumas-port.json").read_text(encoding="utf-8"))
    for name, p in port.items():
        if local:
            text = (local / p["source"]).read_bytes().decode()
        else:
            with urllib.request.urlopen(URL + p["source"], timeout=60) as r:
                text = r.read().decode()
        if sha(text) != p["sha256_source"]:
            sys.exit(f"{name}: the downloaded file is not the expected one")
        lines = text.splitlines(keepends=True)
        for start, end, new in reversed(p["edits"]):
            lines[start:end] = new
        text = "".join(lines)
        if sha(text) != p["sha256_ported"]:
            sys.exit(f"{name}: the ported file is not the expected one")
        (TARGET / name).write_bytes(text.encode())
    print(f"{len(port)} files fetched, checked and ported")


if __name__ == "__main__":
    main()
