from pathlib import Path
import ast
names={'reproduce','checkdiv','low'}
def deps(name):
 p=Path(name+'.py')
 if not p.exists():p=Path('round3')/p
 if not p.exists():return []
 a=ast.parse(p.read_text())
 for n in ast.walk(a):
  if isinstance(n,ast.ImportFrom):yield n.module
  if isinstance(n,ast.Import):
   for i in n.names:yield i.name
active=set(names)
while active:
 cur=active.pop()
 for k in deps(cur):
  if k not in names:
   active.add(k);names.add(k)
print(' '.join(sorted(n for n in names if Path(n+'.py').exists())))
print(' '.join(sorted(p.stem for p in Path('.').glob('*.py') if p.stem not in names)))
