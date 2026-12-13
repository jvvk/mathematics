"""Run from this directory with python3 -B -u low.py reproduce.py."""
import contextlib,sys,runpy,os
from pathlib import Path
assert __debug__ and sys.dont_write_bytecode
assert Path(sys.argv[0]).name=='reproduce.py'
sys.path.insert(0,'round3')
def check(name):
 with open(name+'.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  a=runpy.run_path('round3/'+name+'.py',run_name='__main__')
 return a
def passed(s):print('PASS',s,flush=True)
def old():
 a=check('check10')
 assert len(a['rows'])==6 and a['u']==8
 assert [a['gcd'](a['H'](0,1),b) for b in ([15,3],[15,2],a['H'](-150,-30))]==[[1],[17,1],[1]]
 assert Path('check10.log').read_text()==Path('round3/check10.out').read_text()
 passed('10 and above, 12 -> 7 -> 0')
 a=check('check9')
 assert len(a['S'])==3159 and not a['compatible'](22,[(11,14,18)])
 assert sum(map(len,a['counts'].values()))==2+4+11
 passed('9, 50 -> 14 -> 0')
 import certfix
 sys.modules['cert12']=certfix
 a=check('check8')
 assert a['stats']=={'19':119,8:42,9:12,10:11,11:4,12:2,14:1}
 passed('8, 119 -> 72 -> 0')
 a=check('check7')
 assert len(a['S'])==47319 and len(a['js'])==153
 passed('7, 226 -> 153 -> 18')
 return a
def fresh(a):
 from probe import Js
 assert a['left']==Js
 from lin import middle7
 from unit import easy
 from split import split
 from residual import verify17
 with open('fresh.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  split(Js[5])
  verify17(a["S"])
  for i in [11,14]:easy(Js[i],[[0]*12])
 passed('7, exceptional roots at indices 5,17 and prime 17 at indices 11,14')
 with open('middle.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  covered=middle7(Js,a['S'])
 passed('7, eight sets starting at 10')
 return [i for i,J in enumerate(Js) if i not in [5,11,14,17] and J not in covered]

def finish(a):
 left=fresh(a)
 assert left==[2,3,4,10,12,13]
 assert 17 not in left
 from final11 import verify11
 from probe import Js
 with open('order11.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  V={i:[t for c,t in a['S'] if any(t[:3]) and all(t[k-7]==c for k in Js[i])] for i in (3,4,10)}
  import safeguards
  safeguards.boundary(V)
  verify11(V)
 passed('7, three sets starting at 11')
 from exceptional import check12
 with open('exceptional.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  safeguards.extra()
  check12()
 passed('7, index 12 at prime 17')
 assert [i for i in left if i not in [3,4,10,12]]==[2,13]
 import verify2,verify13
 with open('last2.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  verify2.run()
 passed('7, index 2 at prime 17')
 with open('last13.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  verify13.run()
 passed('7, index 13 at prime 17')
 passed('7, 18 -> 0. Every multiplicity is at most 6 in a nontrivial example.')
if __name__=='__main__':finish(old())
