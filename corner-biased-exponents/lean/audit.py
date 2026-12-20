"""Check the proof in one fresh process, with local options scoped to each module."""
import os, re, subprocess, tempfile
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
names = Path('verify.sh').read_text().split('for mod in ')[1].split('\ndo\n')[0].replace('\\','').split()
if set(names) != {p.stem for p in Path('.').glob('*.lean')}:
    raise ValueError('Mismatch in module list')
seen={'Mathlib'}
body=['import Mathlib']
for name in names:
    s = Path(name+'.lean').read_text()
    imports=re.findall(r'^import (\w+)',s,re.M)
    if not set(imports)<=seen: raise ValueError((name,imports))
    seen.add(name)
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',s): raise ValueError(name)
    s=re.sub(r'^import (\w+)','',s,flags=re.M)
    body.extend(["-- Source module " + name,'section',s,'end' if 'noncomputable section' in s else '', 'end'])
source = "\n".join(body) + "\n"
standalone=Path('../Corner.lean')
if standalone.exists() and standalone.read_text()!=source:
    raise ValueError('Standalone source differs from modules')
with tempfile.TemporaryDirectory() as d:
    src=Path(d)/'All.lean'
    src.write_text(source)
    run = ['lean'] if 'LEAN_PATH' in os.environ else ['lake','env','lean']
    print(len(names), 'source modules', flush=True)
    subprocess.run(run+['--version'],check=True)
    result=subprocess.run(run+[str(src)], text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(result.stdout, end='')
    if result.returncode or 'sorryAx' in result.stdout: raise SystemExit(1)
    for thm in ['Corner.full','Corner.exponents']:
        if f"'{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in result.stdout:
            raise ValueError(thm)
    if not standalone.exists(): standalone.write_text(source)
    print('Combined check passed.')
