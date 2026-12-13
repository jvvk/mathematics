import sys
sys.path.insert(0,'round3')
import initial as a
S,js=a.cases(7)
assert a.Counter(r for J,r in js)=={7:74,8:46,9:13,10:11,11:4,12:3,13:1,14:1}
from pathlib import Path
assert '19 226 after 5 153' in Path('check7.log').read_text()
import ast
p=Path('exploratory/driver.txt').read_text()
assert len([l for l in p.splitlines() if l.startswith(" passed('Check")])==27
def tests(p):
 t=ast.parse(p)
 for n in ast.walk(t):
  if isinstance(n,ast.FunctionDef):
   n.body=[x for x in n.body if not(isinstance(x,ast.Expr) and ast.unparse(x).startswith('passed('))]
 return ast.unparse(t)
p='\n'.join(l for l in p.splitlines() if 'a[\'Counter\']' not in l and '19 226 after 5' not in l)
assert tests(p)==tests(Path('reproduce.py').read_text()).replace('redirect_stdout','redirect_stdout').replace('runpy, os','runpy')
print('PASS aggregate counts and driver equivalence')
