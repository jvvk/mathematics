"""Optional negative controls. Run from lean/ after lake build.
Require a Lean proof failure for each single edit. No timeout, import
failure, crash or syntax error qualifies as a rejection.
"""
from pathlib import Path
import subprocess, tempfile, re

root=Path(__file__).resolve().parents[1]
src=(root/'RoundRobin.lean').read_text()
edits=[
    ('factor','((k : ℚ) + 1) / (k + 2)','((k : ℚ) + 1) / (k + 3)'),
    ('update','then f k * s i else s j','then s i else s j'),
    ('rotation','Runs (q ++ [a]) w','Runs (a :: q) w'),
    ('score','j.val + (1:ℚ)','j.val + (2:ℚ)')]
with tempfile.TemporaryDirectory(dir=root) as t:
    for name,old,new in edits:
        if src.count(old)!=1:
            raise ValueError(old)
        f=Path(t)/'Test.lean'
        f.write_text(src.replace(old,new))
        r=subprocess.run(['lake','env','lean',str(f.relative_to(root))],cwd=root,
                         text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT, timeout=90)
        ds=[d for d in r.stdout.splitlines() if 'error' in d.lower()]
        if (r.returncode!=1 or not re.search(r'error: (unsolved goals|Type mismatch|Application type mismatch|Tactic |linarith failed|tactic)',r.stdout)
            or re.search(r'unknown module|unexpected token|maximum number of heartbeats|stack overflow|panic|unknown identifier|invalid import',r.stdout,re.I)):
            raise RuntimeError(f'{name} inconclusive or accepted\n{r.stdout[:800]}')
        print(name, 'rejected',ds[0].split('error:',1)[-1][:80])
