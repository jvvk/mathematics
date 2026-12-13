"""Run from this directory with python3 -B -u low.py reproduce.py."""
import contextlib,sys,runpy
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
 passed('Check 3, multiplicity 10 and above, 12 -> 7 -> 0')
 a=check('check9')
 assert len(a['S'])==3159 and not a['compatible'](22,[(11,14,18)])
 assert sum(map(len,a['counts'].values()))==2+4+11
 passed('Check 4, multiplicity 9, linear restrictions')
 passed('Check 5, multiplicity 9, homogeneous exclusions and first two endpoints')
 passed('Check 6, multiplicity 9, endpoints 11 and 12, 50 -> 14 -> 0')
 import certfix
 sys.modules['cert12']=certfix
 a=check('check8')
 assert a['stats']=={'19':119,8:42,9:12,10:11,11:4,12:2,14:1}
 passed('Check 2, low homogeneous ideals for multiplicity 8')
 passed('Check 7, multiplicity 8, first 54 exclusions')
 passed('Check 8, multiplicity 8, eleven intermediate sets')
 passed('Check 9, multiplicity 8, small centroid at 17')
 passed('Check 10, multiplicity 8, unit centroid at 17')
 passed('Check 11, multiplicity 8, row starting at 12 at prime 17')
 passed('Check 12, multiplicity 8, deep comparison at 17')
 passed('Check 13, multiplicity 8, corrected six-root calculation and exceptional tuples')
 passed('Check 14, multiplicity 8, deep comparison at 19, 119 -> 72 -> 0')
 a=check('check7')
 assert len(a['S'])==47319 and len(a['js'])==153
 assert a['Counter'](r for J,r in a['js'])=={7:74,8:46,9:13,10:11,11:4,12:3,13:1,14:1}
 assert '19 226 after 5 153' in Path('check7.log').read_text()
 passed('Check 1, centroid counts and labels at 5')
 passed('Check 15, multiplicity 7, 226 -> 153 -> 18')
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
 passed('Check 17, indices 11 and 14 at prime 17')
 passed('Check 18, index 5, one smaller root')
 passed('Check 19, index 17, two smaller roots')
 with open('middle.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  covered=middle7(Js,a['S'])
 passed('Check 16, eight sets starting at 10')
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
 passed('Check 20, three sets starting at 11, pivot 7 and nonzero top')
 passed('Check 21, three sets starting at 11, homogeneous branch')
 passed('Check 22, three sets starting at 11, pivot 9')
 from exceptional import check12
 with open('exceptional.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  safeguards.extra()
  check12()
 passed('7, index 12 at prime 17')
 assert [i for i in left if i not in [3,4,10,12]]==[2,13]
 import verify2,verify13
 with open('last2.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  verify2.run()
 passed('Check 23, indices 2 and 12, rows starting below 12')
 passed('Check 24, indices 2 and 12, common row and repeated labels')
 passed('Check 25, indices 2 and 12, deep lifts')
 with open('last13.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  verify13.run()
 passed('Check 26, index 13, unit patterns at 17')
 passed('Check 27, index 13, low ratios and final ramified lift')
 passed('7, 18 -> 0. Every multiplicity is at most 6 in a nontrivial example.')
if __name__=='__main__':finish(old())
