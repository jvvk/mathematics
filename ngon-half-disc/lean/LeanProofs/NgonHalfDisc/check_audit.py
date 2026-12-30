"""Check the complete output of lake env lean LeanProofs/NgonHalfDisc/Main.lean on stdin."""
import re
import sys
from collections import Counter
from pathlib import Path

root = Path(__file__).parent
names = re.findall(r'^#print axioms (\S+)', (root/'All.lean').read_text(), re.M)
decls = [name for path in root.glob('*.lean') for name in
         re.findall(r'^(?:theorem|lemma) (\S+)', path.read_text(), re.M)]
assert len(names) == len(set(names)) == len(decls), 'incomplete audit or duplicate names'
assert Counter(name.split('.')[-1] for name in decls) == Counter(name.split('.')[-1] for name in names)
records = []
for line in sys.stdin:
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line.rstrip())
    if match:
        records.append(match.groups())
    elif line.strip():
        raise SystemExit('Unexpected Lean output: ' + line)
assert [name for name, _ in records] == names, 'audit and All.lean disagree'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
assert all(set(axioms.split(', ')) <= allowed for _, axioms in records)
for ax, count in Counter(ax for _, ax in records).items():
    print(count, ax)
print(len(records), 'public declarations')
