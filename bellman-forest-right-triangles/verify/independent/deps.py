"""Claude: code-and-input version of one run_all.sh item.

python3 deps.py hash <command words...>     print a 16-hex hash of the item's inputs
python3 deps.py list <command words...>     list them
python3 deps.py newer <result> <command...> exit 1 if any input is newer than <result> (used once, to seed hashes)

Inputs: every local .py file the command names, closed under local imports ('import X' / 'from X import' where X.py
is in this folder), plus every data file (*.json, *.npz, *.txt) in the folders those sources name with a relative
path ('../...' strings: the first certificates' weight tables), plus the local data files they name literally,
excluding result files and caches of run_all.sh items."""

import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
IMP = re.compile(
    r"^\s*(?:from\s+([A-Za-z_]\w*)\s+import|import\s+([A-Za-z_][\w, ]*))", re.MULTILINE
)
REL = re.compile(r"""['"](\.\./[^'"{}]*/)""")
LIT = re.compile(r"""['"]([\w\-.]+\.(?:json|npz|txt))['"]""")


def results() -> set:
    out = set()
    for line in open(os.path.join(HERE, "run_all.sh")):
        p = line.split()
        if len(p) > 2 and p[0] == "add" and p[2] != "-":
            out.add(p[2])
        m = re.match(r"CACHE\[\w+\]=(\S+)", line)
        if m:
            out.add(m.group(1))
    return out


def inputs(words) -> list:
    todo = [
        w for w in words if w.endswith(".py") and os.path.exists(os.path.join(HERE, w))
    ]
    seen, data = set(), set()
    res = results()
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        src = open(os.path.join(HERE, f), errors="replace").read()
        for a, b in IMP.findall(src):
            for name in (
                [a] if a else [x.strip().split(" as ")[0] for x in b.split(",")]
            ):
                if os.path.exists(os.path.join(HERE, name + ".py")):
                    todo.append(name + ".py")
        for d in REL.findall(src):
            full = os.path.normpath(os.path.join(HERE, d))
            if os.path.isdir(full):
                data.update(
                    os.path.join(full, x)
                    for x in os.listdir(full)
                    if x.endswith((".json", ".npz", ".txt"))
                )
        for x in LIT.findall(src):
            if x not in res and os.path.exists(os.path.join(HERE, x)):
                data.add(os.path.join(HERE, x))
    return sorted(os.path.join(HERE, f) for f in seen) + sorted(data)


def digest(words) -> str:
    h = hashlib.sha256()
    for f in inputs(words):
        h.update(os.path.relpath(f, HERE).encode() + b"\0" + open(f, "rb").read())
    return h.hexdigest()[:16]


if __name__ == "__main__":
    mode, rest = sys.argv[1], sys.argv[2:]
    if mode == "hash":
        print(digest(rest))
    elif mode == "list":
        print("\n".join(os.path.relpath(f, HERE) for f in inputs(rest)))
    elif mode == "newer":
        ref = os.path.getmtime(os.path.join(HERE, rest[0]))
        new = [
            os.path.relpath(f, HERE)
            for f in inputs(rest[1:])
            if os.path.getmtime(f) > ref + 1
        ]
        print(" ".join(new))
        sys.exit(1 if new else 0)
